from dataclasses import dataclass, replace
import sympy as sp
from formalgen.genome import DynObject, DynMorphism, Genome, load_units


@dataclass
class FieldObject:
    name: str
    scale: str
    coord: object
    interval: tuple
    state: dict
    env: dict
    law: dict
    boundary: list
    params: dict


def discretize(field, basis):
    """Project a spatial field and retain its pointwise approximation residual."""
    z, coordinate_unit = field.coord if isinstance(field.coord, tuple) else (field.coord, 'm')
    lo, hi = map(sp.sympify, field.interval)
    r, x = sp.Dummy('r'), (z-lo)/(hi-lo)
    collocation = basis == 'linear' or basis.startswith('collocation:')
    n = int(basis.split(':')[1]) if basis.startswith('collocation:') else 2 if basis == 'linear' else 1
    nodes = [sp.Rational(i, n-1) for i in range(n)] if n > 1 else [sp.Rational(1, 2)]
    phi = [sp.prod((x-b)/(a-b) for b in nodes if a != b) for a in nodes]
    if basis == 'first_mode': phi = [sp.sin(sp.pi*x)]
    coefficients = {u: sp.symbols(f'{u.func.__name__}_0:{n}') for u in field.state}
    reconstruction = {u: sum(a*p for a, p in zip(coefficients[u], phi)) for u in field.state}
    apply = lambda expr: sp.sympify(expr).subs({u.func: sp.Lambda(z, v) for u, v in reconstruction.items()}).doit()
    fluxes = {sp.diff(u, z).subs(z, end): sp.Dummy(f'flux_{i}_{j}')
              for i, u in enumerate(field.state) for j, end in enumerate((lo, hi))}
    equations = [apply((eq.lhs-eq.rhs).xreplace(fluxes) if not collocation else eq.lhs-eq.rhs) for eq in field.boundary]
    natural = [eq for eq in equations if eq.free_symbols & set(fluxes.values())]
    strong = [eq for eq in equations if eq != 0 and eq not in natural]
    flux = sp.solve(natural, list(fluxes.values()), dict=True)[0] if natural else {}
    all_coefficients = [a for group in coefficients.values() for a in group]
    elimination = sp.solve(strong, all_coefficients, dict=True) if strong else [{}]
    if not elimination: raise NotImplementedError('Boundary conditions are inconsistent with the chosen basis.')
    elimination = elimination[0]
    reconstruction = {u: v.subs(elimination, simultaneous=True) for u, v in reconstruction.items()}
    if any(v.free_symbols & set(map(sp.Symbol, field.env)) for v in reconstruction.values()): raise NotImplementedError('Time-dependent essential boundaries need environment derivatives.')
    active = [a for a in all_coefficients if a not in elimination]
    if not active: raise NotImplementedError('Boundary elimination leaves no dynamic coefficient.')
    U = sp.Matrix(list(reconstruction.values()))
    jacobian = U.jacobian(active)
    laws = sp.Matrix([apply(field.law[u]) for u in field.state])
    integral = lambda v: (hi-lo)*sp.integrate(sp.expand(v.subs(z, lo+(hi-lo)*r)), (r, 0, 1))
    if collocation:
        rows = []
        for i, value in enumerate(U):
            count = sum(a in value.free_symbols for a in active)
            points = nodes if not elimination else [sp.Rational(j+1, count+1) for j in range(count)]
            rows += [(i, lo+(hi-lo)*point) for point in points if count]
        mass = sp.Matrix([[v.subs(z, point) for v in jacobian.row(i)] for i, point in rows])
        rhs = sp.Matrix([laws[i].subs(z, point) for i, point in rows])
    else:
        mass = (jacobian.T*jacobian).applyfunc(integral)
        rhs = (jacobian.T*laws).applyfunc(integral)
        for i, u in enumerate(field.state):
            diffusion = apply(sp.diff(field.law[u], sp.diff(u, z, 2)))
            for end, sign in ((lo, -1), (hi, 1)):
                q = fluxes[sp.diff(u, z).subs(z, end)]
                if q in flux:
                    correction = flux[q].subs(elimination, simultaneous=True)-sp.diff(U[i], z).subs(z, end)
                    rhs += jacobian.row(i).T.subs(z, end)*diffusion.subs(z, end)*sign*correction
    rates = (mass.inv()*rhs).applyfunc(sp.simplify)
    residual = (jacobian*rates-laws).applyfunc(sp.simplify)
    provenance = dict(basis=basis, method='collocation' if collocation else 'Galerkin',
                      boundary_treatment='coefficient elimination' if collocation else 'coefficient and natural flux elimination',
                      coordinate=str(z), coordinate_unit=coordinate_unit, interval=list(map(str, (lo, hi))),
                      reconstruction={u.func.__name__: str(v) for u, v in reconstruction.items()},
                      field_units={u.func.__name__: unit for u, unit in field.state.items()},
                      polynomial_in_coefficients=all(v.is_polynomial(*active) for v in rates),
                      approximation_residual={u.func.__name__: str(v) for u, v in zip(field.state, residual)},
                      boundary_residual=[str(sp.simplify(apply(eq.lhs-eq.rhs))) for eq in field.boundary])
    units = {str(a): field.state[u] for u, group in coefficients.items() for a in group if a in active}
    return DynObject(field.name, field.scale, units, field.env.copy(), dict(zip(map(str, active), rates)),
                     field.params.copy(), provenance=provenance)


def moment(field_or_coefficients, weight):
    """Integrate the first listed field and record whether its scalar dynamics close."""
    source = discretize(field_or_coefficients, 'linear') if isinstance(field_or_coefficients, FieldObject) else field_or_coefficients
    p = source.provenance
    z, (lo, hi) = sp.Symbol(p['coordinate']), tuple(map(sp.sympify, p['interval']))
    name, reconstruction = next(iter(p['reconstruction'].items()))
    weight = weight(z) if callable(weight) else sp.sympify(weight)
    expression = sp.simplify(sp.integrate(weight*sp.sympify(reconstruction), (z, lo, hi)))
    declarations = source.state | source.env | {k: v[1] for k, v in source.params.items()} | {str(z): p['coordinate_unit']}
    units = {k: sp.S.One if v == 1 else sp.Symbol(k) for k, v in load_units().items()}
    def unit(e):
        if e.is_Number or e == sp.pi: return sp.Integer(1)
        if e.is_Symbol: return sp.sympify(declarations[str(e)].replace('^', '**'), locals=units)
        if e.is_Add: return unit(e.args[0])
        if e.is_Mul: return sp.prod(unit(a) for a in e.args)
        return unit(e.base)**e.exp
    target_name = name+'_moment'
    child, record = reduce(Genome([source], [], []), 0, {target_name: expression})
    if record['compatible']:
        arrow = child.morphisms[-1]
        return replace(arrow, name=target_name, dst=replace(arrow.dst, scale='observable'),
                       provenance=arrow.provenance | dict(weight=str(weight)))
    provenance = dict(terminal_observable=True, weight=str(weight), **record)
    target = DynObject(target_name, 'observable', {target_name: str(unit(weight)*sp.sympify(p['field_units'][name], locals=units)*sp.sympify(p['coordinate_unit'], locals=units))},
                       {}, {}, source.params.copy(), provenance=provenance)
    return DynMorphism(source, target, {target_name: expression}, {}, target_name, provenance.copy())


class reduce:
    def __new__(cls, g, index, beta):
        """Test solvable coordinate fibers, including inverse branches.

        Keep the source diagram and append a certified reduction branch or a field-free observable.
        """
        source = g.objects[index]
        beta = {str(k): sp.sympify(v) for k, v in beta.items()}
        states = list(map(sp.Symbol, source.state))
        coordinates = {k: sp.Dummy(k) for k in beta}
        inverse = sp.solve([v-coordinates[k] for k, v in beta.items()], states, dict=True) if any(v.free_symbols & set(states) for v in beta.values()) else [{}]
        push = sp.Matrix(list(beta.values())).jacobian(states) * sp.Matrix(list(source.f.values()))
        fields = [push.subs(branch, simultaneous=True).applyfunc(sp.simplify) for branch in inverse]
        if any(v.has(sp.I) for field in fields for v in field):
            raise NotImplementedError('Reduction needs real inverse branches; no compatibility verdict was assigned.')
        hidden = [x for x in states if any(x in f.free_symbols for f in fields)]
        differing = any(any(sp.simplify(a-b) != 0 for a, b in zip(fields[0], f)) for f in fields[1:])
        witness = str(hidden[0]) if hidden else str(states[0]) if differing else None
        field = fields[0].xreplace({v: sp.Symbol(k) for k, v in coordinates.items()})
        original = sp.prod(sp.denom(sp.together(v)) for v in list(beta.values())+list(source.f.values()))
        for denominator in [sp.denom(sp.together(v)) for v in field]:
            pulled = denominator.subs({sp.Symbol(k): v for k, v in beta.items()}, simultaneous=True)
            if witness is None and not sp.cancel(original/pulled).is_polynomial(*states):
                raise NotImplementedError('Reduced field introduces a new pole; singular fibers need a separate proof.')
        record = dict(reduction={k: str(v) for k, v in beta.items()}, compatible=witness is None,
                      pushforward=dict(zip(beta, map(str, field))))
        declarations = source.state | source.env | {k: v[1] for k, v in source.params.items()}
        # Keep named length units because the numerical coordinates are not rescaled.
        units = {k: sp.S.One if v == 1 else sp.Symbol(k) for k, v in load_units().items()}
        def unit(expr):
            if expr.is_Number or expr == sp.pi: return sp.Integer(1)
            if expr.is_Symbol: return sp.sympify(declarations[str(expr)].replace('^', '**'), locals=units)
            if expr.is_Add: return unit(expr.args[0])
            if expr.is_Mul: return sp.prod(unit(a) for a in expr.args)
            if expr.is_Pow: return unit(expr.base)**expr.exp
            return sp.Integer(1)
        target = DynObject(source.name+'_reduced', source.scale, {k: str(unit(v)) for k, v in beta.items()},
                           source.env.copy(), dict(zip(beta, field)), source.params.copy(), source.functions.copy(),
                           dict(reduced=True, **record), source.bounds.copy())
        edge = len(g.objects)-1
        morphism = DynMorphism(source, target, beta, {k: sp.Symbol(k) for k in source.env},
                               f'reduce_{edge}', dict(target='declared', **record))
        if witness is not None:
            record['witness'] = witness
            target.scale, target.env, target.f = 'observable', {}, {}
            target.provenance = dict(terminal_observable=True, **record)
            morphism.alpha_env, morphism.provenance = {}, target.provenance.copy()
            return replace(g, observables=g.observables+[morphism]), record
        descriptors = {k: v for k, v in source.provenance.get('descriptors', {}).items()
                       if beta.get(k) == sp.Symbol(k)}
        if descriptors: target.provenance.update(augmented=list(descriptors), descriptors=descriptors)
        routes = [r | dict(path=[i+(i >= edge) for i in r['path']]) for r in g.routes]
        study = g.study | (dict(output=next(iter(beta))) if g.study.get('output') not in beta else {})
        return replace(g, objects=g.objects+[target], morphisms=g.morphisms[:edge]+[morphism]+g.morphisms[edge:],
                       lineage=g.lineage+[dict(edit='reduce', site=index, **record)], study=study, routes=routes), record

    @staticmethod
    def slab_first_mode(pde_fragment, thickness_symbol):
        """Reduce the shifted first sine coefficient under a constant boundary.

        The surface value enters as a prescribed input, so the ODE holds for every value a declared
        equilibrium function could supply; that function's arguments stay source metadata.
        """
        o, r = pde_fragment, pde_fragment['reduction']
        if not r['applicable']:
            return dict(generality_failure=r['reason'], reduction='slab_first_mode', boundary=r['boundary'])
        state = {c['symbol']: c['unit'] for c in o['state']}
        env = {c['symbol']: c['unit'] for c in o['env']}
        params = {p['symbol']: (p['value'], p['unit'], p['bounds'], p['source_span'], *([p['sign']] if 'sign' in p else [])) for p in o['params']}
        symbols = {k: sp.Symbol(k) for k in state | env | params}
        functions = {f['name']: f for f in o['functions']}
        c = symbols[next(iter(state))]
        name = r['equilibrium_function']
        if name in functions: env[name] = functions[name]['unit']
        equilibrium = sp.Symbol(name)
        diffusivity = sp.sympify(r['diffusivity'], locals=symbols)
        # One sealed face doubles the diffusion length, so the thickness may be an expression such as 2*h.
        tau = sp.sympify(thickness_symbol, locals=symbols)**2 / (sp.pi**2 * diffusivity)
        a = sp.Symbol('_mode')
        mode = DynObject(o['name'], o['scale'], {str(a): state[str(c)]}, env,
                         {str(a): (sp.pi*equilibrium/2-a)/tau}, params, o['functions'])
        child, _ = reduce(Genome([mode], [], []), 0, {c: 2*a/sp.pi})
        rate = sp.collect(sp.expand(child.objects[-1].f[str(c)]), 1/tau)
        return DynObject(o['name'], o['scale'], state, env, {str(c): rate}, params,
                         [f for f in o['functions'] if f['name'] != name], dict(reduction='slab_first_mode', assumption='leading eigenmode',
                         boundary=r['boundary'], tau=str(tau), equilibrium_input=dict(symbol=name, relation=functions.get(name)),
                         source_equations=o['field_equations'],
                         parameter_status={p['symbol']: p['status'] for p in o['params']},
                         reason=r['reason']))

