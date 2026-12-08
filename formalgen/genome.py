from dataclasses import dataclass, field, replace
from pathlib import Path
import json
import numpy as np
import sympy as sp


def load_units():
    """Read dimensions only, with numerical conversions left to the fixture."""
    base = {name: sp.Symbol(name) for name in ('m', 'kg', 's', 'K', 'A', 'mol')}
    return {name: sp.sympify(expr, locals=base)
            for name, expr in json.loads(Path(__file__).with_name('units.json').read_text()).items()}


def dimension(expr, declarations, units):
    e = sp.sympify(expr)
    if e.is_Number or e == sp.pi: return sp.Integer(1)
    if e.is_Symbol: return sp.sympify(declarations[str(e)].replace('^', '**'), locals=units)
    ds = [dimension(a, declarations, units) for a in e.args]
    if e.func == sp.Add: return ds[0] if all(sp.simplify(d/ds[0]) == 1 for d in ds) else sp.nan
    if e.func == sp.Mul: return sp.prod(ds)
    if e.func == sp.Pow: return ds[0]**e.exp
    if e.func == sp.Abs: return ds[0]
    return sp.Integer(1) if all(d == 1 for d in ds) else sp.nan


@dataclass
class DynObject:
    """Parameter tuples optionally end with a sign, defaulting to any."""
    name: str
    scale: str
    state: dict[str, str]
    env: dict[str, str]
    f: dict[str, sp.Expr]
    params: dict[str, tuple]
    functions: list[dict] = field(default_factory=list)
    provenance: dict = field(default_factory=dict)
    bounds: dict = field(default_factory=dict)
    quantities: dict = field(default_factory=dict)

    def __str__(self):
        factors = self.provenance.get('factors')
        return f"{' ⊗ '.join(factors)}\nstate={self.state}\nf={self.f}\nparams={self.params}" if factors else repr(self)


def augment(object, descriptors):
    """Adjoin fixed specimen coordinates with zero dynamics."""
    descriptors = object.provenance.get('descriptors', {}) | {str(k): v for k, v in descriptors.items()}
    return replace(object, state=object.state | {k: v[1] for k, v in descriptors.items()},
                   f=object.f | dict.fromkeys(descriptors, sp.Integer(0)),
                   params={k: v for k, v in object.params.items() if k not in descriptors},
                   bounds=object.bounds | {k: v[2] for k, v in descriptors.items() if v[2] is not None},
                   quantities=object.quantities.copy(), functions=object.functions.copy(),
                   provenance=object.provenance | dict(augmented=list(descriptors), descriptors=descriptors))


@dataclass
class DynMorphism:
    src: DynObject
    dst: DynObject
    alpha: dict[str, sp.Expr]
    alpha_env: dict[str, sp.Expr]
    name: str = ''
    provenance: dict = field(default_factory=dict)

    def signature(self):
        return str([self.src.f, self.alpha, self.alpha_env, self.dst.f])

    @property
    def jacobian(self):
        return sp.Matrix(list(self.alpha.values())).jacobian(sp.symbols(list(self.src.state)))

    def residual(self):
        mapped = {sp.Symbol(k): v for k, v in (self.alpha | self.alpha_env).items()}
        return (self.jacobian * sp.Matrix(list(self.src.f.values())) -
                sp.Matrix(list(self.dst.f.values())).subs(mapped, simultaneous=True)).applyfunc(sp.simplify)

    def transported_field(self, inverse, inverse_env=None):
        """Express the pushed field in the declared target coordinates."""
        substitution = {sp.Symbol(k): v for k,v in (inverse | (inverse_env or {})).items()}
        field = (self.jacobian * sp.Matrix(list(self.src.f.values()))).subs(substitution, simultaneous=True)
        nonlinear = any(v.free_symbols & set(map(sp.Symbol,self.src.state)) for v in self.jacobian)
        return dict(zip(self.dst.state, map(sp.factor, field) if nonlinear else field))


def declared_target(T, S, alpha):
    m = DynMorphism(T, S, alpha, {k: sp.Symbol(k) for k in S.env}, provenance=dict(target='declared'))
    return m, m.residual()


def transient_test(response, margin=0.05):
    """Consume ordered samples over the declared finite observation interval."""
    values = np.asarray(response, dtype=float)
    peak = values[np.argmax(np.abs(values))]
    plateau = values[-1]
    tolerance = margin*abs(peak)
    reversal = bool(np.any(values > tolerance) and np.any(values < -tolerance))
    return dict(passed=bool(abs(peak)-abs(plateau) > margin*abs(peak) or reversal),
                peak=float(peak), plateau=float(plateau), reversal=reversal, margin=margin,
                reversal_tolerance=float(tolerance))


@dataclass
class Genome:
    """Chain edges precede alternative routes.

    Functor components map each source object to its indexed target object.
    """
    objects: list[DynObject]
    morphisms: list[DynMorphism]
    lineage: list[dict]
    study: dict = field(default_factory=dict)
    classification: dict = field(default_factory=dict)
    routes: list[dict] = field(default_factory=list)
    functor: dict | None = None
    observables: list[DynMorphism] = field(default_factory=list)

    @property
    def route_names(self):
        pairs = [(r['start'], r['end']) for r in self.routes]
        return [f'route_{a}_{b}'+(f'_{i}' if (a, b) in pairs[:i] else '') for i, (a, b) in enumerate(pairs)]

    def canonical(self):
        import json
        def obj(o):
            names = list(o.state) + list(o.env) + list(o.params)
            rename = {sp.Symbol(k): sp.Symbol(f"v{i}") for i, k in enumerate(names)}
            expr = lambda v: str(sp.expand(sp.sympify(v).xreplace(rename)))
            record = [o.scale, list(o.state.values()), list(o.env.values()),
                    [expr(v) for v in o.f.values()],
                    [(str(v[0]), v[1], v[4] if len(v) > 4 else 'any') for v in o.params.values()]]
            if o.provenance.get('descriptors'):
                record.append([(names.index(k), str(v[0]), v[1], v[4]) for k, v in o.provenance['descriptors'].items()])
            return record
        arrows = []
        for m in self.morphisms:
            names = list(m.src.state) + list(m.src.env) + list(m.src.params)
            names += [k for k in m.dst.params if k not in names]
            rename = {sp.Symbol(k): sp.Symbol(f"v{i}") for i,k in enumerate(names)}
            arrows.append([[next((i for i,o in enumerate(self.objects) if o is endpoint), None) for endpoint in (m.src,m.dst)],
                           [[str(sp.expand(sp.sympify(v).xreplace(rename))) for v in d.values()] for d in [m.alpha,m.alpha_env]]])
        payload = [[obj(o) for o in self.objects], arrows, self.routes,
                           self.functor and (self.functor['objects'], self.functor['morphisms'],
                                             self.functor['target'].canonical(),
                                             {i:([next((j for j,o in enumerate(objects) if o is endpoint),None) for objects,endpoint in
                                                   [(self.objects,m.src),(self.functor['target'].objects,m.dst)]],m.signature())
                                              for i,m in self.functor['components'].items()})]
        if self.functor and 'inverses' in self.functor:
            payload.append({i: {k: str(v) for k,v in inverse.items()}
                            for i,inverse in self.functor['inverses'].items()})
        if self.observables:
            payload.append([(next(i for i,o in enumerate(self.objects) if o is m.src), obj(m.dst),
                             {k: str(v) for k,v in m.alpha.items()}) for m in self.observables])
        return json.dumps(payload, sort_keys=True)


def interface(morphism):
    """Type the ports the map reads as (quantity, unit, scale class), states then environment, in source order.

    Quantity is the declared role or None. A scale label outside scales.json is its own class.
    """
    from formalgen.patterns import ports
    src = morphism.src
    classes = json.loads(Path(__file__).with_name('scales.json').read_text())['classes']
    scale = next((name for name, row in classes.items() if src.scale in row['labels']), src.scale)
    return tuple(tuple((src.quantities.get(k), (src.state | src.env)[k], scale) for k in names) for names in ports(morphism))


def join_errors(mine, theirs):
    """Name each port on which the donor map cannot join the recipient map. An undeclared quantity matches any."""
    from formalgen.patterns import ports
    errors = []
    for kind, a, b, typed_a, typed_b in zip(('state', 'environment'), ports(mine), ports(theirs), interface(mine), interface(theirs)):
        if len(a) != len(b):
            errors.append(dict(port=(b[len(a):] or a[len(b):])[0], reason=f'donor map reads {len(b)} {kind} ports and the recipient offers {len(a)}'))
        for x, y, (qx, ux, sx), (qy, uy, sy) in zip(a, b, typed_a, typed_b):
            if qx and qy and qx != qy or ux != uy:
                errors.append(dict(port=y, reason=f'donor port {y} is {qy} in {uy} and recipient port {x} is {qx} in {ux}'))
            elif sx != sy:
                errors.append(dict(port=y, reason=f'donor scale {theirs.src.scale} and recipient scale {mine.src.scale} lie in different scale classes'))
    return errors


def interface_errors(genome):
    """Check endpoint ports and map units."""
    units = load_units()
    def unit(text):
        return sp.sympify(text.replace('^', '**'), locals=units)
    # A join records the ports it could not bind, so a forced rewire or substitution is refused here by name.
    errors = [dict(square=f"{entry['edit']} at {entry['site']}", **e) for entry in genome.lineage
              if isinstance(entry.get('argument'), dict) for e in entry['argument'].get('refused', [])]
    for o in genome.objects:
        for k in o.provenance.get('template', o).state if 'family' in o.provenance else []:
            if len({o.state[k+'_'+i] for i in o.provenance['family']}) != 1:
                errors.append(dict(square=o.name, port=k, reason='family sibling state unit mismatch'))
    for i,m in enumerate(genome.morphisms):
        square = m.name or f'{m.src.name} → {m.dst.name}'
        for actual, expected in zip((m.src,m.dst),genome.objects[i:i+2] if i < len(genome.objects)-1 and 'reduction' not in m.provenance else (m.src,m.dst)):
            if actual is not expected or (actual.scale,actual.state,actual.env,actual.quantities) != (expected.scale,expected.state,expected.env,expected.quantities):
                errors.append(dict(square=square, reason='endpoint quantity, unit, or scale mismatch'))
        if any(all(o is not endpoint for o in genome.objects) for endpoint in (m.src, m.dst)):
            errors.append(dict(square=square, reason='endpoint absent from diagram'))
        declarations = m.src.state | m.src.env | {k:v[1] for k,v in (m.src.params | m.dst.params).items()}
        for mapping, ports in ((m.alpha,m.dst.state),(m.alpha_env,m.dst.env)):
            if set(mapping) != set(ports):
                errors.append(dict(square=square, reason='map does not cover target ports'))
                continue
            for k,v in mapping.items():
                if mapping is m.alpha and sp.sympify(v).is_Symbol and str(v) in m.src.state:
                    role_a, role_b = m.src.quantities.get(str(v)), m.dst.quantities.get(k)
                    misplaced = k in m.src.state and str(v) != k
                    if m.dst.scale != 'observable' and not set(m.src.state) & set(m.dst.state) and len(m.src.state) == len(m.dst.state):
                        misplaced |= list(m.src.state).index(str(v)) != list(m.dst.state).index(k)
                    if misplaced or role_a and role_b and role_a != role_b:
                        errors.append(dict(square=square, port=k, reason='state port role or position mismatch', source=str(v)))
                undeclared = set(map(str,sp.sympify(v).free_symbols)) - set(declarations)
                forbidden = m.src.env if mapping is m.alpha else m.src.state
                if set(map(str,sp.sympify(v).free_symbols)) & set(forbidden):
                    errors.append(dict(square=square, port=k, reason='state and environment maps have crossed dependencies'))
                if undeclared or sp.simplify(dimension(v,declarations,units)/unit(ports[k])) != 1 and sp.sympify(v) != 0:
                    errors.append(dict(square=square, port=k, reason='undeclared map symbol or unit mismatch'))
    return errors


def rewire(morphism, src, dst):
    rename = {sp.Symbol(old): sp.Symbol(new) for old, new in zip(morphism.src.state, src.state)}
    return DynMorphism(src, dst,
                       {k: sp.sympify(v).xreplace(rename) for k,v in zip(dst.state, morphism.alpha.values())},
                       {k: sp.sympify(v).xreplace(rename) for k,v in morphism.alpha_env.items()},
                       morphism.name, morphism.provenance.copy())


# Delayed re-exports keep direct imports of the smaller modules acyclic.
def __getattr__(name):
    from importlib import import_module
    modules = {
        'fields': ('FieldObject', 'discretize', 'moment', 'reduce'),
        'leanexpr': ('_lean_term', 'lean_theorems'),
        'leangen': ('lean_genome',),
    }
    for module, names in modules.items():
        if name in names:
            return getattr(import_module('formalgen.'+module), name)
    raise AttributeError(name)
