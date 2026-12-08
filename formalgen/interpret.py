"""Compile explicit ODE records and marked slab reductions while retaining unsupported source relations."""
import ast
import re
from copy import deepcopy
import sympy as sp
from formalgen.genome import DynObject, DynMorphism, Genome
from formalgen.fields import reduce


def expression(text):
    """Read a mathematical expression without executing Python from proposal data."""
    operators = {ast.Add: lambda a,b:a+b, ast.Sub:lambda a,b:a-b, ast.Mult:lambda a,b:a*b,
                 ast.Div:lambda a,b:a/b, ast.Pow:lambda a,b:a**b}
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) in (int,float): return sp.sympify(node.value)
        if isinstance(node, ast.Name): return sp.pi if node.id=='pi' else sp.Symbol(node.id)
        if isinstance(node, ast.BinOp) and type(node.op) in operators: return operators[type(node.op)](read(node.left),read(node.right))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub): return -read(node.operand)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
            return {'exp':sp.exp,'sin':sp.sin,'cos':sp.cos,'tan':sp.tan,'atan':sp.atan,'acos':sp.acos,'log':sp.log,'sqrt':sp.sqrt,'abs':sp.Abs,'Abs':sp.Abs}.get(node.func.id,sp.Function(node.func.id))(*map(read,node.args))
        raise ValueError('Proposal contains nonmathematical syntax')
    return read(ast.parse(text,mode='eval').body)


def parse(text, inputs=(), symbol=None):
    """Keep division premises before SymPy can cancel them."""
    text = text.replace('^', '**')
    if '=' in text and symbol is not None:
        left, text = text.split('=', 1)
        if left.strip() != symbol:
            raise ValueError('Readout equation has a different left-hand side')
    if inputs:
        text = re.sub(r'\b('+'|'.join(map(re.escape, inputs))+r')\s*\(\s*t\s*\)', r'\1', text)
    text = text.strip()
    tree = ast.parse(text, mode='eval')
    # Check original syntax because cancellation can hide branch restrictions.
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and (not isinstance(node.func, ast.Name) or node.func.id not in ('sin', 'cos', 'exp', 'tan', 'atan', 'abs', 'Abs')):
            raise NotImplementedError('Function requires an explicit interpretation')
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) and not expression(ast.unparse(node.right)).is_Integer:
            raise NotImplementedError('Noninteger powers need branch-aware interpretation')
    value = expression(text)
    if value.has(sp.zoo, sp.oo, -sp.oo, sp.nan):
        raise NotImplementedError('Expression is undefined')
    if any(p.is_Pow and not p.exp.is_Integer for p in sp.preorder_traversal(value)):
        raise NotImplementedError('Noninteger powers need branch-aware interpretation')
    guards = []
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            guards.append(str(expression(ast.unparse(node.right))))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            power = expression(ast.unparse(node.right))
            if power.is_negative:
                guards.append(str(expression(ast.unparse(node.left))))
    return value, guards


def reduced(row):
    """A diffusion field whose extraction claims the slab premises compiles as its leading-eigenmode ODE."""
    return row['template'] in ('first_order_diffusion', 'pde_fragment') and bool(row['reduction']) and row['reduction']['applicable']


def bound(value):
    """Infinity is an interval endpoint, never a field-expression symbol."""
    text = str(value).strip().lower()
    if text in ('inf', '+inf', 'oo', '+oo'): return sp.oo
    if text in ('-inf', '-oo'): return -sp.oo
    return expression(str(value))


def parameter(p):
    bounds, sign = list(map(str, p['bounds'])), p.get('sign', 'any')
    if bounds and any(isinstance(ast.parse(b, mode='eval').body, ast.Compare) for b in bounds):
        endpoints = {}
        for text in bounds:
            node = ast.parse(text, mode='eval').body
            if not (isinstance(node, ast.Compare) and len(node.ops) == 1
                    and isinstance(node.left, ast.Name) and node.left.id == p['symbol']):
                raise ValueError('Bounds must be endpoints or comparisons on the parameter itself')
            value = expression(ast.unparse(node.comparators[0]))
            if isinstance(node.ops[0], ast.Gt) and value == 0:
                sign = 'positive'
            elif isinstance(node.ops[0], (ast.GtE, ast.LtE)):
                key = 'lower' if isinstance(node.ops[0], ast.GtE) else 'upper'
                if key in endpoints: raise ValueError('Repeated bound endpoint')
                endpoints[key] = value
            else:
                raise ValueError('Only closed parameter intervals and strict positivity are supported')
        if endpoints and set(endpoints) != {'lower', 'upper'}:
            raise ValueError('A parameter interval needs both endpoints')
        bounds = [endpoints['lower'], endpoints['upper']] if endpoints else []
    else:
        bounds = list(map(bound, bounds))
    if bounds and len(bounds) != 2: raise ValueError('A parameter interval needs two endpoints')
    return (p['value'], p['unit'], tuple(bounds) if bounds else None, p['source_span'],
            *([sign] if 'sign' in p or sign == 'positive' else []))


def interpret(lift_record):
    """Accept an ordered connected explicit-ODE component in the Lift dictionary."""
    record = deepcopy(lift_record)
    objects, arrows, observables, unresolved, guards = {}, [], [], [], []
    # Bounds, quantities, and routes are optional mathematical metadata, never inferred.
    for row in record['objects']:
        name = row['name']
        env = {re.sub(r'\s*\(\s*t\s*\)$', '', s['symbol']): s['unit'] for s in row['env']}
        approximation = {}
        if reduced(row):
            # Lean then covers this ODE for the thickness average, never the source field equation.
            slab = reduce.slab_first_mode(row, row['reduction']['thickness_symbol'])
            env, rates = slab.env, {k: (v, []) for k, v in slab.f.items()}
            approximation = dict(approximation=dict(subject=name, scope='Lean checks the reduced ODE; the source field '
                                 'equations and the reduction error are outside the proof', **slab.provenance))
        elif (row['template'] not in ('explicit_ode', 'relaxation_to_equilibrium')
                or not row['state'] or any(s['rate'] is None for s in row['state'])):
            unresolved.append(dict(subject=name, source=row, reason='Slab reduction not applicable: '+row['reduction']['reason']
                                   if row['reduction'] and not row['reduction']['applicable'] else 'No supported explicit state field: give every state an '
                                   'explicit rate, list algebraic outputs as readouts of the system they read, or declare an applicable reduction'))
            continue
        else:
            try:
                rates = {s['symbol']: parse(s['rate'], env) for s in row['state']}
            except (ValueError, SyntaxError, NotImplementedError) as error:
                unresolved.append(dict(subject=name, reason=str(error), source=row))
                continue
        params = {}
        try:
            for p in row['params']:
                params[p['symbol']] = parameter(p)
            bounds = {k: tuple(map(bound, v)) for k, v in
                      (row.get('bounds', {}) | {d['symbol']: (d['lower'], d['upper']) for d in row.get('domains', [])}).items()}
            bounds = {k: v for k, v in bounds.items() if v != (-sp.oo, sp.oo)}
        except (ValueError, SyntaxError, NotImplementedError) as error:
            unresolved.append(dict(subject=name, reason=f'Parameter or domain bounds: {error}', source=row))
            continue
        objects[name] = DynObject(name, row['scale'], {s['symbol']: s['unit'] for s in row['state']},
                                 env,
                                 {k: v[0] for k, v in rates.items()}, params,
                                 [f for f in row['functions'] if f['name'] not in env], dict(source_record=row, **approximation),
                                 bounds,
                                 row.get('quantities', {}))
        guards += [dict(subject=name, object=name, expression=g, source=s['rate'])
                   for s in row['state'] for g in rates[s['symbol']][1]]
    # A map into a system without dynamics is a readout: an algebraic function of the source state, listed on its host system.
    rows, host = {row['name']: row for row in record['objects']}, {name: name for name in objects}
    for row in record['morphisms']:
        target = rows.get(row['dst'])
        if (row['src'] in host and row['dst'] not in objects and target and target['template'] == 'static_fragment'
                and any(s['rate'] is None for s in target['state'])):
            home, units = rows[host[row['src']]], {s['symbol']: s['unit'] for s in target['state']}
            for k, v in (row['alpha'].items() if isinstance(row['alpha'], dict) else ((r['symbol'], r['expression']) for r in row['alpha'])):
                if str(v).strip() != k and k not in objects[host[row['src']]].state and all(r['symbol'] != k for r in home['readout']):
                    home['readout'].append(dict(symbol=k, expression=str(v), source_symbol=k, source_span=row['span']))
                    home['readout_units'].append(dict(symbol=k, unit=units.get(k, '1')))
            for q in target['params']:  # the readout's own parameters move with it
                if q['symbol'] not in objects[host[row['src']]].params:
                    home['params'].append(q)
                    objects[host[row['src']]].params[q['symbol']] = parameter(q)
            host[row['dst']], row['as_readout'] = host[row['src']], True
    unresolved = [u for u in unresolved if u['subject'] not in host or u['subject'] in objects]
    for i, row in enumerate(record['morphisms']):
        if row.get('as_readout'):
            continue
        if row['src'] not in objects or row['dst'] not in objects:
            unresolved.append(dict(subject=f'map_{i}', reason='Map endpoint is not a supported system; if the target is an algebraic '
                                   'function of the source state, list it as a readout of the source system', source=row))
            continue
        maps = []
        try:
            for key in ('alpha', 'alpha_env'):
                entries = row[key].items() if isinstance(row[key], dict) else ((r['symbol'], r['expression']) for r in row[key])
                parsed = {re.sub(r'\s*\(\s*t\s*\)$', '', k) if key == 'alpha_env' else k:
                          parse(v, objects[row['src']].env) for k, v in entries}
                maps.append({k: v[0] for k, v in parsed.items()})
                guards += [dict(subject=f'map_{i}', object=row['src'], expression=g, source=row)
                           for v in parsed.values() for g in v[1]]
        except (ValueError, SyntaxError, NotImplementedError) as error:
            unresolved.append(dict(subject=f'map_{i}', reason=str(error), source=row))
            continue
        arrows.append(DynMorphism(objects[row['src']], objects[row['dst']], *maps, f'map_{i}',
                                  dict(target='declared', source_record=row)))
    # Follow the declared maps, not the listing order. Keep the longest chain; other objects remain visible.
    def longest(obj, seen):
        tails = [longest(m.dst, seen+[obj]) for m in arrows if m.src is obj and all(m.dst is not s for s in seen+[obj])]
        return [obj] + max(tails, key=len, default=[])
    component = max((longest(o, []) for o in objects.values()), key=len, default=[])
    chain = [next(m for m in arrows if m.src is a and m.dst is b) for a, b in zip(component, component[1:])]
    unresolved += [dict(subject=o.name, reason='Outside the longest declared chain', source=o.provenance['source_record'])
                   for o in objects.values() if all(o is not c for c in component)]
    included = [m for m in arrows if any(m.src is o for o in component) and any(m.dst is o for o in component)]
    included = chain + [m for m in included if all(m is not c for c in chain)]
    for m in arrows:
        if all(m is not e for e in included):
            unresolved.append(dict(subject=m.name, reason='Outside compiled component', source=m.provenance['source_record']))
    for obj in component:
        for field in [] if 'approximation' in obj.provenance else obj.provenance['source_record'].get('field_equations', []):
            unresolved.append(dict(subject=obj.name, reason='Separate field relation is not compiled', source=field))
        row = obj.provenance['source_record']
        parsed, failed = {}, {}
        for r in row.get('readout') or []:
            try:
                parsed[r['symbol']] = parse(r['expression'], obj.env, r['symbol'])
            except (ValueError, SyntaxError, NotImplementedError) as error:
                failed[r['symbol']] = str(error)
        # An unsupported readout drops itself and the readouts written through it, never its siblings.
        while blocked := {k for k, v in parsed.items() if set(map(str, v[0].free_symbols)) & failed.keys()}:
            failed |= dict.fromkeys(blocked, 'Readout uses an unsupported readout')
            parsed = {k: v for k, v in parsed.items() if k not in blocked}
        unresolved += [dict(subject=f"{obj.name}.{r['symbol']}", reason=failed[r['symbol']], source=r)
                       for r in row.get('readout') or [] if r['symbol'] in failed]
        if not parsed:
            continue
        try:
            pending, resolved = {sp.Symbol(k): v[0] for k, v in parsed.items()}, {}
            while pending:
                ready = [k for k, v in pending.items() if not v.free_symbols & (pending.keys() - set(map(sp.Symbol, obj.state)))]
                if not ready:
                    raise NotImplementedError('Cyclic readout definitions')
                for k in ready:
                    resolved[k] = pending.pop(k).subs(resolved, simultaneous=True)
            target = DynObject(obj.name+'_readout', 'observable', {r['symbol']: r['unit'] for r in row['readout_units'] if r['symbol'] in parsed},
                               {}, {}, obj.params.copy(), provenance=dict(source_record=row['readout']))
            readout = DynMorphism(obj, target, {k: resolved[sp.Symbol(k)] for k in parsed}, {}, f'readout_{len(observables)}')
            observables.append(readout)
            guards += [dict(subject=readout.name, object=obj.name, expression=str(expression(g).subs(resolved, simultaneous=True)), source=row['readout'])
                       for _, gs in parsed.values() for g in gs]
        except (ValueError, SyntaxError, NotImplementedError) as error:
            unresolved.append(dict(subject=obj.name, reason=str(error), source=row['readout']))
    # Free prose describes source meaning; only explicit quantity IDs type ports.
    interpretation = dict(scope=[o.name for o in component], unresolved=unresolved, denominator_conditions=guards,
                          approximations=[o.provenance['approximation'] for o in component if 'approximation' in o.provenance],
                          assumptions=record.get('assumptions', []), source_fidelity='not_assessed',
                          quantities={o.name: o.quantities | {q['symbol']: q['quantity'] for q in
                                      o.provenance['source_record'].get('quantity_roles', [])} for o in component},
                          supported='Explicit ODE states, leading-eigenmode slab reductions listed under approximations, declared maps, '
                                    'and algebraic readouts; no inferred dynamics or scale connections')
    if not component or not (included or observables):  # one system with readouts is a checkable diagram
        return None, interpretation
    # Route indices refer to the original map order and must survive chain ordering.
    by_name = {m.name: i for i, m in enumerate(included)}
    positions = {o.name: i for i, o in enumerate(component)}
    routes = []
    for r in record.get('routes', []):
        names = [record['objects'][r[k]]['name'] for k in ('start', 'end')]
        if any(n not in positions for n in names) or any(f'map_{i}' not in by_name for i in r['path']):
            unresolved.append(dict(subject='route', reason='Declared route uses an unsupported endpoint or map', source=r))
        else:
            route = dict(start=positions[names[0]], end=positions[names[1]], path=[by_name[f'map_{i}'] for i in r['path']])
            # The chain compared with itself proves nothing, so it is recorded and never checked.
            if route['path'] == list(range(route['start'], route['end'])):
                interpretation.setdefault('vacuous_routes', []).append(r)
            else:
                routes.append(route)
    genome = Genome(component, included, [], study=dict(rate_units=True), routes=routes, observables=observables)
    interpretation['objects'] = [o.name for o in component]
    interpretation['morphisms'] = [m.name for m in included]
    return genome, interpretation
