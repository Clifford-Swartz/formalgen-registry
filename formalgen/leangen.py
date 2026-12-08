from functools import reduce as fold
from itertools import product
import sympy as sp
import re
from formalgen.lean_static import _term as literal_term, _condition
from formalgen.leanexpr import _lean_term, lean_theorems, tangents, tan_derivative
from formalgen.leanbounds import trig_facts


def lean_genome(genome):
    """Retain domains in derivative and map obligations."""
    objects, morphisms = genome.objects.copy(), genome.morphisms.copy()
    pairs = [(name, 'route', list(range(r['start'], r['end'])), r['path']) for name, r in zip(genome.route_names, genome.routes)]
    if genome.functor:
        f, target = genome.functor, genome.functor['target']
        objects += [o for o in target.objects if all(o is not old for old in objects)]
        offset = len(morphisms)
        morphisms += target.morphisms
        pairs += [(name.replace('route_', 'route_target_', 1), 'route', [offset+i for i in range(r['start'],r['end'])], [offset+i for i in r['path']]) for name, r in zip(target.route_names, target.routes)]
        components = {}
        for j,m in f['components'].items():
            components[j] = len(morphisms)
            morphisms.append(m)
        pairs += [(f'nat_{j}', 'naturality', [components[j], offset+k], [j, components[j+1]]) for j,k in f['morphisms'].items()]
    # A series connect keeps its driver root. The projection of the product onto it is one more instantiated morphism.
    driver = genome.objects[0].provenance.get('projection')
    if driver is not None:
        from formalgen.genome import DynMorphism
        objects.append(driver)
        morphisms.append(DynMorphism(genome.objects[0], driver, {k: sp.Symbol(k) for k in driver.state}, {k: sp.Symbol(k) for k in driver.env}, 'projection'))
    params = sorted({k for o in objects for k in o.params})
    names = {k: f'p{i}' for i,k in enumerate(params)}
    functions = {f['name']: f for o in objects for f in o.functions}
    function_names = {k: f'q{i}' for i,k in enumerate(functions)}
    declarations = (f' ({" ".join(names.values())} : ℝ)' if names else '') + ''.join(
        f' ({function_names[k]} : ' + ' → '.join(['ℝ']*(len(f['args'])+1)) + ')' for k,f in functions.items())
    intervals = {k: tuple(v[2]) if v[2] is not None else (v[0],v[0])
                 for o in objects for k,v in o.params.items() if v[2] is not None or v[0] is not None}
    positive = sorted({k for o in objects for k,v in o.params.items() if len(v) > 4 and v[4] == 'positive'})
    declarations += ''.join(f' (hp{names[k]} : ' +
        (f'{_lean_term(sp.Rational(str(lo)), {}, {})} ≤ {names[k]}' if lo != -sp.oo else 'True') + ' ∧ ' +
        (f'{names[k]} ≤ {_lean_term(sp.Rational(str(hi)), {}, {})}' if hi != sp.oo else 'True') + ')'
        for k, (lo, hi) in intervals.items())
    declarations += ''.join(f' (hpos{names[k]} : 0 < {names[k]})' for k in positive)
    family = genome.objects[0].provenance.get('parameter_conditions', [])
    declarations += ''.join(f' (hpc{i} : {_condition(c, names, dict.fromkeys(names, "Real"))})' for i,c in enumerate(family))
    args = ' '.join(list(names.values()) + list(function_names.values()) + ['hp'+names[k] for k in intervals] + ['hpos'+names[k] for k in positive] + [f'hpc{i}' for i in range(len(family))])
    call = lambda name: f'({name} {args})' if args else name
    vector = lambda entries: '(fun j => match j.val with ' + ' '.join(
        f'| {i} => {v}' for i,v in enumerate(entries[:-1])) + f' | _ => {entries[-1]})' if entries else 'Fin.elim0'
    text, records = ['import Dyn', '', 'set_option maxHeartbeats 1000000', 'noncomputable section', 'namespace Generated', 'open FormalGen', ''], []
    object_domains, map_records = [], []
    # A declared state box may end at an exact multiple of pi, as the chart theta in (-pi/4, pi/4).
    endpoint = lambda b: _lean_term(
        sp.sympify(b) if sp.sympify(b).free_symbols or sp.sympify(b).has(sp.pi) else sp.Rational(str(b)), names, {})
    domain_pair = lambda value, lo, hi: '(' + (f'{endpoint(lo)} < {value}' if lo != -sp.oo else 'True') + ' ∧ ' + (f'{value} < {endpoint(hi)}' if hi != sp.oo else 'True') + ')'
    def facts(o, at='x'):
        entries = [(j, k, o.bounds[k]) for j, k in enumerate(o.state) if k in o.bounds]
        pattern = ', '.join(f'⟨hl{j}, hu{j}⟩' for j, k, b in entries)
        lines = [f'rcases hd with ' + (f'⟨{pattern}⟩' if len(entries) > 1 else pattern)] if entries else []
        lines += [f'(try have hz{j} : 0 < {at} {j} := lt_of_le_of_lt (by positivity) hl{j})'
                  for j, k, b in entries]
        lines += [f'have hp{names[k]}l := hp{names[k]}.1; have hp{names[k]}u := hp{names[k]}.2' for k in intervals]
        return lines + [f'have hp{names[k]}e : {names[k]} = {_lean_term(sp.Rational(str(lo)), {}, {})} := le_antisymm hp{names[k]}u hp{names[k]}l' for k, (lo, hi) in intervals.items() if lo == hi]
    equalities = ', '.join('hp'+names[k]+'e' for k, (lo, hi) in intervals.items() if lo == hi)
    closer = (f'(try simp only [{equalities}]); ' if equalities else '') + 'first | assumption | positivity | linarith | nlinarith'
    for i,o in enumerate(objects):
        scope = names | {k:f'(x {j})' for j,k in enumerate(o.state)} | {k:f'(e {j})' for j,k in enumerate(o.env)}
        original = {r['symbol']:r['rate'] for r in o.provenance.get('source_record',{}).get('state',[])}
        if o.env:
            original = {k:re.sub(r'\b('+'|'.join(map(re.escape,o.env))+r')\s*\(\s*t\s*\)', r'\1', v)
                        for k,v in original.items()}
        field = vector([literal_term(original[k],scope,dict.fromkeys(scope,'Real')) if k in original else
                        _lean_term(v,scope,function_names) for k,v in o.f.items()])
        dom = ' ∧ '.join(domain_pair(f'x {j}', *o.bounds[k]) for j, k in enumerate(o.state) if k in o.bounds) or 'True'
        object_domains.append(dom)
        text += [f'abbrev obj{i}{declarations} : DynObjC where', f'  n := {len(o.state)}',
                 f'  m := {len(o.env)}', f'  f := fun x e => {field}'] + ([f'  dom := fun x => {dom}'] if dom != 'True' else []) + ['']
    for i,m in enumerate(morphisms):
        source = next(j for j,o in enumerate(objects) if o is m.src)
        target = next(j for j,o in enumerate(objects) if o is m.dst)
        unsupported = {e.func.__name__ for v in m.alpha.values() for e in sp.preorder_traversal(sp.sympify(v))
                       if e.is_Function and e.func not in (sp.sin, sp.cos, sp.exp, sp.tan, sp.atan) and
                       (e.func.__name__ not in function_names or e.free_symbols & set(map(sp.Symbol,m.src.state)))}
        if unsupported:
            records.append(dict(square=m.name or f'{m.src.name} → {m.dst.name}', dynmorc='not_instantiated',
                                reason='unsupported function ' + ', '.join(sorted(unsupported)), line_start=0, line_end=0))
            continue
        for label, mapping, ports in [('alpha', m.alpha, m.src.state), ('env', m.alpha_env, m.src.env)]:
            scope = names | {k:f'(x {j})' for j,k in enumerate(ports)}
            original = m.provenance.get('source_record',{}).get('alpha' if label=='alpha' else 'alpha_env',{})
            body = vector([literal_term(original[k],scope,dict.fromkeys(scope,'Real')) if k in original else
                           _lean_term(v,scope,function_names) for k,v in mapping.items()])
            text += [f'def {label}{i}{declarations} (x : Fin {len(ports)} → ℝ) : Fin {len(mapping)} → ℝ := {body}', '']
        line_start = len('\n'.join(text).splitlines()) + 2
        previous = next((j for j in range(i) if morphisms[j] is m), None)
        if previous is not None and records[previous]['dynmorc'].startswith('instantiated'):
            text += [f'abbrev m{i}{declarations} := {call(f"m{previous}")}', '']
            records.append(records[previous] | dict(term=f'm{i}', line_start=line_start-1, line_end=len('\n'.join(text).splitlines())))
            continue
        on_domain = object_domains[source] != 'True' or object_domains[target] != 'True'
        maps = []
        for j, k in enumerate(m.dst.state):
            if k not in m.dst.bounds: continue
            lo, hi = m.dst.bounds[k]
            scope = names | {s:f'(x {a})' for a,s in enumerate(m.src.state)}
            original = m.provenance.get('source_record',{}).get('alpha',{})
            value = literal_term(original[k],scope,dict.fromkeys(scope,'Real')) if k in original else _lean_term(m.alpha[k],scope,function_names)
            start = len('\n'.join(text).splitlines())+2
            text += [f'theorem maps{i}_{j}{declarations} (x : Fin {len(m.src.state)} → ℝ) (hd : {call(f"obj{source}")}.dom x) :',
                     f'    {domain_pair(value, lo, hi)} := by']
            keys = [s for s in m.src.state if s in m.src.bounds]
            identity = str(m.alpha[k]) in keys and m.src.bounds[str(m.alpha[k])] == (lo, hi)
            if not identity: text += ['  '+line for line in facts(m.src)]
            scope = names | {s:f'(x {a})' for a,s in enumerate(m.src.state)}
            trig_lines, trig_names = trig_facts(m.alpha[k], m.src, scope, function_names)
            text += ['  '+line for line in trig_lines]
            if m.alpha[k].has(sp.pi): text.append('  have hpi := Real.pi_gt_three')
            num, den = sp.fraction(sp.together(m.alpha[k]))
            if identity:
                at = keys.index(str(m.alpha[k])); text += ['  exact hd' + '.2'*at + ('.1' if at < len(keys)-1 else ''), '']
            elif den.free_symbols or den.has(sp.pi):
                scope = names | {s:f'(x {a})' for a,s in enumerate(m.src.state)}
                text += [f'  have hD : 0 < {_lean_term(den, scope, function_names)} := by {closer}']
                divisors = sorted({v.base for v in sp.preorder_traversal(m.alpha[k]) if v.is_Pow and v.exp.is_negative and v.base.free_symbols}, key=str)
                text += [f'  have he{a} : {_lean_term(v, scope, function_names)} ≠ 0 := by {closer}' for a,v in enumerate(divisors)]
                normalized = f'{_lean_term(num, scope, function_names)} / {_lean_term(den, scope, function_names)}'
                text += [f'  have he : {value} = {normalized} := by field_simp' + (' only' if genome.functor and genome.functor.get('inverses') else '') + ' [ne_of_gt hD' + ''.join(f', he{a}' for a in range(len(divisors))) + '] <;> ring', '  rw [he]', '  constructor']
                bounds = m.src.bounds | {p:v for p,v in intervals.items()}
                for sign, bound in [(1, lo), (-1, hi)]:
                    if bound in (-sp.oo, sp.oo):
                        text += ['  · trivial']
                        continue
                    margin = sp.collect(sign*(num-sp.Rational(str(bound))*den), [v for v in sp.Add.make_args(den) if v.is_Pow and v.exp.is_even], func=lambda e: sp.factor_terms(e, sign=False))
                    factors = [v for v in sp.preorder_traversal(margin) if v.is_Add and v.is_polynomial() and sp.Poly(v).total_degree() == 1 and all(str(q) in bounds for q in v.free_symbols) and interval(v,bounds)[0]>0]
                    text += ['  ·'] + [f'    have hf{a} : 0 < {_lean_term(v, scope, function_names)} := by {closer}' for a,v in enumerate(factors)]
                    margin_proof = closer
                    if genome.functor and genome.functor.get('inverses'):
                        reduced = margin.subs({sp.Symbol(p):sp.Rational(str(lo)) for p,(lo,hi) in intervals.items() if lo==hi})
                        variables = sorted(reduced.free_symbols,key=str)
                        box = {v:tuple(map(lambda n:sp.Rational(str(n)),bounds[str(v)])) for v in variables}
                        if reduced.is_polynomial(*variables) and all(sp.degree(reduced,v)<=1 for v in variables):
                            corners = list(product(*[box[v] for v in variables]))
                            values = [reduced.subs(dict(zip(variables,point))) for point in corners]
                            floor = min(values)
                            if floor > 0:
                                text += [f'    have hb{a}_{side} : 0 ≤ {_lean_term(v-box[v][0] if side==0 else box[v][1]-v,scope,function_names)} := by linarith' for a,v in enumerate(variables) for side in (0,1)]
                                certificate = sp.Add(floor,*[sp.Mul(value-floor,*[sp.Mul(v-box[v][0] if point[a]==box[v][1] else box[v][1]-v,1/(box[v][1]-box[v][0]),evaluate=False) for a,v in enumerate(variables)],evaluate=False) for point,value in zip(corners,values) if value!=floor],evaluate=False)
                                margin_proof = (f'simp only [{equalities}]; ' if equalities else '') + f'convert (show (0 : ℝ) < {_lean_term(certificate,scope,function_names)} from by positivity) using 1 <;> ring'
                    text += [f'    have hm : 0 < {_lean_term(margin, scope, function_names)} := by {margin_proof}',
                             '    apply (' + ('lt_div_iff' if sign==1 else 'div_lt_iff') + ' hD).2', '    nlinarith only [hm]', '']
            else:
                used = set(map(str, m.alpha[k].free_symbols))
                premises = ', '.join([f'h{side}{a}' for a,s in enumerate(m.src.state) if s in used and s in m.src.bounds for side in ['l','u']] + [f'hp{names[p]}{side}' for p in intervals if p in used and p not in m.src.state for side in ['l','u']] + [f'hpos{names[p]}' for p in positive if p in used] + trig_names)
                map_closer = closer.replace('| linarith | nlinarith', f'| linarith only [{premises}] | nlinarith only [{premises}]')
                if equalities: text += [f'  simp only [{equalities}] at *']
                text += [f'  constructor <;> first | trivial | ({map_closer})', '']
            map_records.append(dict(square=(m.name or f'{m.src.name} → {m.dst.name}')+'.maps.'+k, obligation='maps', coordinate=k, line_start=start, line_end=len('\n'.join(text).splitlines()), dynmorc='instantiated_on_domain'))
            maps.append(f'{call(f"maps{i}_{j}")} x hd')
        map_proof = 'fun x hd => ' + ('⟨'+', '.join(maps)+'⟩' if len(maps)>1 else maps[0] if maps else 'True.intro')
        line_start = len('\n'.join(text).splitlines()) + 2
        # Transported target fields can contain inverses absent from the state map.
        denominators = list(m.alpha.values()) + list(m.src.f.values()) + list(m.dst.f.values())
        divisors = [p.base for v in denominators for p in sp.preorder_traversal(v) if p.is_Pow and p.exp.is_negative]
        nonzero = [k for k in sorted(set(m.src.params) | set(m.dst.params)) if (k in positive or k in intervals and intervals[k][0] > 0) and any(sp.Symbol(k) in d.free_symbols for d in divisors)]
        proof = lean_theorems(m, nonzero, family).replace('import Prelude\n', '').replace('namespace Generated', f'namespace Edge{i}').replace('end Generated', f'end Edge{i}')
        if genome.functor and genome.functor.get('inverses'): proof = proof.replace('field_simp [', 'field_simp only [')
        text += [proof]
        record = dict(square=getattr(m, 'name', '') or f'{m.src.name} → {m.dst.name}', dynmorc='instantiated', term=f'm{i}', line_start=line_start)
        states = list(m.src.state)
        symbols = set(sp.symbols(states))
        nonlinear = any(v.free_symbols & symbols for v in m.jacobian)
        record['class'] = 'nonlinear' if nonlinear else 'affine'
        if on_domain: record.update(dynmorc='instantiated_on_domain', domain=object_domains[source], target_domain=object_domains[target])
        records.append(record)
        scope = names | {k:f'(x {j})' for j,k in enumerate(states)} if nonlinear else names
        rows = []
        for row in m.jacobian.tolist():
            entries = [f'({_lean_term(v, scope, function_names)}) • (ContinuousLinearMap.proj {j})' for j,v in enumerate(row) if v != 0]
            rows.append(' + '.join(entries) if entries else '0')
        linear = 'ContinuousLinearMap.pi ' + vector(rows)
        if not nonlinear and len(states) == len(m.dst.state) and m.jacobian == sp.eye(len(states))*m.jacobian[0,0]:
            linear = f'({_lean_term(m.jacobian[0,0], names, function_names)}) • ContinuousLinearMap.id ℝ (Fin {len(states)} → ℝ)'
        label = f'jac{i}' if nonlinear else f'lin{i}'
        text += [f'def {label}{declarations}' + (f' (x : Fin {len(states)} → ℝ)' if nonlinear else '') +
                 f' : (Fin {len(states)} → ℝ) →L[ℝ] (Fin {len(m.dst.state)} → ℝ) :=',
                 '  ' + linear, '']
        tans = tangents(m)
        if nonlinear:
            domains = []
            def frechet(e):
                e = sp.sympify(e)
                if e.is_Symbol and str(e) in states:
                    return f'(hasFDerivAt_apply (𝕜 := ℝ) {states.index(str(e))} x)'
                if not e.free_symbols & symbols:
                    return f'(hasFDerivAt_const {_lean_term(e, scope, function_names)} x)'
                if e.func in (sp.Add, sp.Mul):
                    return fold(lambda a,b: f'({a}.{"add" if e.func == sp.Add else "mul"} {b})', map(frechet,e.args))
                if e.func == sp.Pow:
                    p, base = frechet(e.base), _lean_term(e.base, scope, function_names)
                    if e.exp < 0:
                        if e.base not in domains: domains.append(e.base)
                        p = f'((hasDerivAt_inv hn{domains.index(e.base)}).comp_hasFDerivAt x {p})'
                        base = f'({base})⁻¹'
                    return p if e.exp == -1 else f'((hasDerivAt_pow {abs(int(e.exp))} {base}).comp_hasFDerivAt x {p})'
                if e.func == sp.tan:
                    return f'({tan_derivative(f"hT{tans.index(e)}", _lean_term(e.args[0], scope, function_names))}.comp_hasFDerivAt x {frechet(e.args[0])})'
                return f'({frechet(e.args[0])}.{"arctan" if e.func == sp.atan else e.func.__name__})'
            witnesses = [frechet(v) for v in m.alpha.values()]
            hypotheses = f' (hd : {call(f"obj{source}")}.dom x)' if on_domain else ''.join(f' (hn{j} : {_lean_term(v,scope,function_names)} ≠ 0)' for j,v in enumerate(domains))
            text += [f'theorem deriv{i}{declarations} : ∀ (x : Fin {len(states)} → ℝ){hypotheses},',
                     f'    HasFDerivAt {call(f"alpha{i}")} ({call(f"jac{i}")} x) x := by',
                     '  intro x ' + ('hd' if on_domain else ' '.join(f'hn{j}' for j in range(len(domains))))] + (['  '+line for line in facts(m.src)] + [f'  have hn{j} : {_lean_term(v,scope,function_names)} ≠ 0 := by {closer}' for j,v in enumerate(domains)] if on_domain else []) + [
                     f'  have hT{a} : {_lean_term(v.args[0],scope,function_names)} ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩' for a,v in enumerate(tans)] + [
                     f'  unfold alpha{i} jac{i}', '  apply hasFDerivAt_pi.mpr', '  intro j', '  fin_cases j']
            for witness in witnesses:
                text += [f'  · convert {witness} using 1 <;> ext <;> simp <;> ' +
                         (('first | (ring; done) | (field_simp [' + ', '.join(f'hn{j}' for j in range(len(domains))) + '] <;> ring <;> simp)') if domains else 'ring')]
            text += ['']
            if domains and not on_domain:
                record.update(dynmorc='not_instantiated', reason='state-dependent division needs a global nonzero proof or a restricted state domain',
                              line_end=len('\n'.join(text).splitlines()))
                record.pop('term')
                continue
        if not nonlinear:
            offset = vector([_lean_term(v.subs(dict.fromkeys(symbols, 0)), names, function_names) for v in m.alpha.values()])
            text += [f'theorem apply{i}{declarations} (z : Fin {len(states)} → ℝ) : {call(f"lin{i}")} z + {offset} = {call(f"alpha{i}")} z := by',
                '  funext j', f'  fin_cases j <;> simp [lin{i}, alpha{i}] <;> ring', '',
                f'theorem deriv{i}{declarations} (x : Fin {len(states)} → ℝ) : HasFDerivAt {call(f"alpha{i}")} {call(f"lin{i}")} x := by',
                f'  have he : {call(f"alpha{i}")} = (fun z => {call(f"lin{i}")} z + {offset}) := by funext z; exact ({call(f"apply{i}")} z).symm',
                f'  rw [he]; exact {call(f"lin{i}")}.hasFDerivAt.add_const _', '']
        text += [f'theorem trajectory{i}{declarations} : ∀ (x : ℝ → Fin {len(states)} → ℝ) (e : ℝ → Fin {len(m.src.env)} → ℝ) (t : ℝ),',
            f'    {call(f"obj{source}")}.dom (x t) → HasDerivAt x ({call(f"obj{source}")}.f (x t) (e t)) t →',
            f'    HasDerivAt (fun r => {call(f"alpha{i}")} (x r)) ({call(f"obj{target}")}.f ({call(f"alpha{i}")} (x t)) ({call(f"env{i}")} (e t))) t := by',
            '  intro x e t hxdom h']
        trajectory = names | {k:f'(x t {j})' for j,k in enumerate(states)} | {k:f'(e t {j})' for j,k in enumerate(m.src.env)}
        for j,k in enumerate(states):
            text += [f'  have hx{j} : HasDerivAt (fun r => x r {j}) {_lean_term(m.src.f[k], trajectory, function_names)} t := by\n    convert hasDerivAt_pi.mp h {j} using 1 <;> simp [obj{source}] <;> ring']
        text += ['  apply hasDerivAt_pi.mpr', '  intro j', '  fin_cases j']
        local_params = sorted(set(m.src.params) | set(m.dst.params))
        local_functions = {f['name']: f for o in (m.src,m.dst) for f in o.functions}
        theorem_args = [f'(fun r => x r {j})' for j in range(len(states))] + [f'(fun r => e r {j})' for j in range(len(m.src.env))]
        theorem_args += [names[k] for k in local_params] + [function_names[k] for k in local_functions] + [f'hpc{i}' for i in range(len(family))] + ['t']
        for j,expr in enumerate(m.alpha.values()):
            divisors = [p.base for p in sp.postorder_traversal(sp.sympify(expr)) if p.is_Pow and p.exp.is_negative and p.base.free_symbols & symbols]
            domain = '; '.join([f'have hd := hxdom'] + facts(m.src, '(x t)'))
            premises = [f'(by {domain}; {closer})' for v in divisors] + [f'(by {domain}; exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)' for v in tans]
            hypotheses = [f'hx{k}' for k,s in enumerate(states) if sp.Symbol(s) in sp.sympify(expr).free_symbols]
            nonzero_proofs = [f'(ne_of_gt hpos{names[k]})' if k in positive else f'(ne_of_gt (lt_of_lt_of_le (by norm_num) hp{names[k]}.1))' for k in nonzero]
            text += [f'  · convert Edge{i}.sim_{j} ' + ' '.join(theorem_args+hypotheses+nonzero_proofs+premises) +\
                     f' using 1 <;> first | (funext r; simp [alpha{i}, env{i}, obj{target}] <;> ring) | (simp [alpha{i}, env{i}, obj{target}] <;> ring)']
        derivative = call(f'deriv{i}') if nonlinear and on_domain else f'(fun x _ => {call(f"deriv{i}")} x)'
        jacobian = call(f'jac{i}') if nonlinear else f'(fun _ => {call(f"lin{i}")})'
        # A line with velocity f(x,e) tests the local equation without an ODE solution.
        at_x = f'{call(f"jac{i}")} x' if nonlinear else call(f'lin{i}')
        text += [f'theorem commutes{i}{declarations} (x : Fin {len(states)} → ℝ) (hd : {call(f"obj{source}")}.dom x) (e : Fin {len(m.src.env)} → ℝ) :',
            f'    ({at_x}) ({call(f"obj{source}")}.f x e) = {call(f"obj{target}")}.f ({call(f"alpha{i}")} x) ({call(f"env{i}")} e) := by',
            f'  let y : ℝ → Fin {len(states)} → ℝ := fun r => x + r • {call(f"obj{source}")}.f x e',
            '  have hy : y 0 = x := by simp [y]',
            f'  have h : HasDerivAt y ({call(f"obj{source}")}.f x e) 0 := by',
            f'    simpa [y] using (hasDerivAt_const 0 x).add ((hasDerivAt_id (0 : ℝ)).smul_const ({call(f"obj{source}")}.f x e))',
            f'  have hs := {call(f"trajectory{i}")} y (fun _ => e) 0 (by simpa only [hy] using hd) (by simpa only [hy] using h)',
            f'  have hD : HasFDerivAt {call(f"alpha{i}")} ({at_x}) (y 0) := by simpa only [hy] using ({derivative} x hd)',
            '  simpa only [hy] using (hD.comp_hasDerivAt 0 h).unique hs', '',
            f'def m{i}{declarations} : DynMorC {call(f"obj{source}")} {call(f"obj{target}")} :=',
            f'  DynMorC.ofDerivOn {call(f"alpha{i}")} {call(f"env{i}")} {jacobian} {derivative} ({map_proof}) {call(f"commutes{i}")}', '',
            f'theorem m_alpha{i}{declarations} (x : Fin {len(states)} → ℝ) : {call(f"m{i}")}.alpha x = {call(f"alpha{i}")} x := rfl',
            f'theorem m_env{i}{declarations} (x : Fin {len(m.src.env)} → ℝ) : {call(f"m{i}")}.alpha_env x = {call(f"env{i}")} x := rfl', '']
        record['line_end'] = len('\n'.join(text).splitlines())
    groups = []
    for i,r in enumerate(records[:len(genome.objects)-1]):
        if r['dynmorc'].startswith('instantiated'):
            if not groups or groups[-1][-1] != i-1 or morphisms[i-1].dst is not morphisms[i].src:
                groups.append([])
            groups[-1].append(i)
    for j,indices in enumerate(groups):
        term = call(f'm{indices[-1]}')
        for i in reversed(indices[:-1]):
            term = f'{call(f"m{i}")}.comp ({term})'
        name = 'child' if len(indices) == len(genome.objects)-1 else f'child{j}'
        records[indices[-1]]['composition'] = name
        text += [f'def {name}{declarations} := {term}', '']
    domain_closer = closer
    for j,inverse in (genome.functor or {}).get('inverses', {}).items():
        i = components[j]; m = morphisms[i]
        if records[i]['class'] != 'nonlinear': continue
        source = next(a for a,o in enumerate(objects) if o is m.src)
        scope = names | {k:f'(x {a})' for a,k in enumerate(m.src.state)} | {k:f'(e {a})' for a,k in enumerate(m.src.env)}
        mapped = {sp.Symbol(k):v for k,v in (m.alpha | m.alpha_env).items()}
        for k,value in zip(m.dst.state, m.jacobian * sp.Matrix(list(m.src.f.values()))):
            start = len('\n'.join(text).splitlines())+2
            target_value = m.dst.f[k].subs(mapped, simultaneous=True)
            divisors = sorted({v.base for expr in [value,target_value] for v in sp.preorder_traversal(expr) if v.is_Pow and v.exp.is_negative and not v.base.is_Number}, key=str)
            text += [f'theorem transport_{j}_{k}{declarations} (x : Fin {len(m.src.state)} → ℝ) (e : Fin {len(m.src.env)} → ℝ) (hd : {call(f"obj{source}")}.dom x) :',
                     f'    {_lean_term(value,scope,function_names)} = {_lean_term(target_value,scope,function_names)} := by']
            text += ['  '+line for line in facts(m.src)] + [f'  have hn{a} : {_lean_term(v,scope,function_names)} ≠ 0 := by {domain_closer}' for a,v in enumerate(divisors)] + ['  first | (ring; done) | (field_simp [' + ', '.join(f'hn{a}' for a in range(len(divisors))) + '] <;> ring <;> simp)', '']
            records.append(dict(square=f'F_{j}.{k}', obligation='transported field', component='nonlinear',
                                dynmorc='instantiated_on_domain', line_start=start, line_end=len('\n'.join(text).splitlines())))
    for name, obligation, left, right in pairs:
        if any(records[i].get('reason', '').startswith('unsupported function') for i in left+right):
            records.append(dict(square=name, obligation=obligation, dynmorc='not_instantiated',
                                reason='route contains an unsupported function', line_start=0, line_end=0))
            continue
        start = next(j for j,o in enumerate(objects) if o is morphisms[(left or right)[0]].src)
        divisors = set()
        for path in (left, right):
            state = {sp.Symbol(k): sp.Symbol(k) for k in objects[start].state}
            for i in path:
                divisors.update(p.base.subs(state,simultaneous=True) for v in morphisms[i].alpha.values() for p in sp.preorder_traversal(v) if p.is_Pow and p.exp.is_negative and not p.base.is_Number)
                state = {sp.Symbol(k): sp.sympify(v).subs(state, simultaneous=True) for k,v in morphisms[i].alpha.items()}
        scope = names | {k:f'(x {j})' for j,k in enumerate(objects[start].state)}
        state_symbols = set(map(sp.Symbol, objects[start].state))
        on_domain = (obligation == 'naturality' and any(records[i]['class'] == 'nonlinear' for i in left[:1]+right[-1:])) or any(v.free_symbols & state_symbols for v in divisors)
        hypotheses = (f' (hd : {call(f"obj{start}")}.dom x)' if on_domain else ''.join(f' (hn{i} : {_lean_term(v, scope, function_names)} ≠ 0)' for i,v in enumerate(sorted(divisors,key=str))))
        application = lambda path, label: fold(lambda x,i: f'{call(f"{label}{i}")} ({x})', path, 'x')
        members = lambda path, field: fold(lambda x,i: f'{call(f"m{i}")}.{field} ({x})', path, 'x')
        indices = set(left+right) | {next(j for j,m in enumerate(morphisms) if m is morphisms[i]) for i in left+right}
        definitions = ', '.join(f'alpha{i}' for i in sorted(indices))
        aliases = [f'm{i}' for i in sorted(indices) if any(morphisms[i] is m for m in morphisms[:i])]
        maps = ', '.join(aliases + [f'm_alpha{i}' for i in sorted(indices) if f'm{i}' not in aliases])
        environments = ', '.join(aliases + [f'm_env{i}' for i in sorted(indices) if f'm{i}' not in aliases] + [f'env{i}' for i in sorted(indices)])
        closer = f'funext j\n  fin_cases j <;> simp [{definitions}] <;> ' + ('(try ring) <;> (try field_simp) <;> ' if divisors else '') + 'ring'
        if on_domain:
            domain_facts = facts(objects[start]) + [f'have hn{i} : {_lean_term(v,scope,function_names)} ≠ 0 := by {domain_closer} | (field_simp <;> nlinarith)' for i,v in enumerate(sorted(divisors,key=str))]
            closer = '\n  '.join(domain_facts + [f'funext j\n  fin_cases j <;> simp [{definitions}' + (f', {equalities}' if equalities else '') + '] <;> first | (ring; done) | (field_simp [' + ', '.join(f'hn{i}' for i in range(len(divisors))) + '] <;> ring)'])
        record = dict(obligation=obligation, square=name, line_start=len('\n'.join(text).splitlines())+2,
                      dynmorc='instantiated' if all(records[i]['dynmorc'].startswith('instantiated') for i in left+right) else 'not_instantiated')
        if on_domain:
            record.update(component='nonlinear', dynmorc='instantiated_on_domain' if record['dynmorc'] == 'instantiated' else 'not_instantiated',
                          scope='state equality on the declared source domain')
        text += [f'theorem {name}{declarations} (x : Fin {len(objects[start].state)} → ℝ){hypotheses} :',
                 f'    {application(left,"alpha")} = {application(right,"alpha")} := by', f'  {closer}', '']
        if on_domain:
            text += [f'theorem {name}_environment{declarations} (x : Fin {len(objects[start].env)} → ℝ) :',
                     f'    {application(left,"env")} = {application(right,"env")} := by',
                     '  funext j', f'  fin_cases j <;> simp [{environments}] <;> ring', '']
        if record['dynmorc'].startswith('instantiated'):
            for suffix,path in [('left',left),('right',right)]:
                term = (fold(lambda a,i: f'{call(f"m{i}")}.comp ({a})', reversed(path[:-1]), call(f'm{path[-1]}'))
                        if path else f'DynMorC.id {call(f"obj{start}")}')
                text += [f'def {name}_{suffix}{declarations} := {term}', '']
            if on_domain:
                text += [f'theorem {name}_morphism_on_domain{declarations} (x : Fin {len(objects[start].state)} → ℝ){hypotheses} :',
                         f'    {call(name+"_left")}.alpha x = {call(name+"_right")}.alpha x := by',
                         f'  change {members(left,"alpha")} = {members(right,"alpha")}',
                         f'  simpa only [{maps}] using {call(name)} x hd', '']
            # Affine divisors are parameters, so one hypothesis covers every state.
            else: text += [f'theorem {name}_morphism{declarations}{hypotheses} : {call(name+"_left")} = {call(name+"_right")} := by',
                     '  apply DynMorC.ext', '  · funext x',
                     f'    change {members(left,"alpha")} = {members(right,"alpha")}',
                     f'    simpa only [{maps}] using {call(name)} x ' + ' '.join(f'hn{i}' for i in range(len(divisors))),
                     '  · funext x', f'    change {members(left,"alpha_env")} = {members(right,"alpha_env")}',
                     '    funext j', f'    fin_cases j <;> simp [{environments}] <;> ring', '']
        record['line_end'] = len('\n'.join(text).splitlines())
        records.append(record)
    # Readouts retain state and prescribed input dependence, with no target vector field.
    # A map that scales by a parameter reaches a readout divided by it, e.g. arctan (d * r * d⁻¹); the cancellation needs d ≠ 0.
    readout_closer = 'first | (ring; done) | (left; ring; done) | (field_simp [' + ', '.join(f'ne_of_gt hpos{names[k]}' for k in positive) + '] <;> ring <;> simp)'
    uses_inputs = any(
        set(m.src.env) & set(re.findall(r"\b[A-Za-z_]\w*\b", str(expr)))
        for m in genome.observables
        for expr in [*m.alpha.values(), *(r['expression'] for r in m.dst.provenance.get('source_record', []))]
    )

    def input_binder(obj, symbol):
        return f' ({symbol} : Fin {len(obj.env)} → ℝ)' if uses_inputs else ''

    for i, m in enumerate(genome.observables):
        scope = names | {k: f'(x {j})' for j, k in enumerate(m.src.state)} | {k: f'(e {j})' for j, k in enumerate(m.src.env)}
        pending = {r['symbol']:r['expression'] for r in m.dst.provenance.get('source_record',[])}
        rendered = {}
        while pending:
            ready = [k for k,v in pending.items() if not (set(re.findall(r'\b[A-Za-z_]\w*\b',v)) & (pending.keys() - scope.keys()))]
            assert ready, 'Cyclic readout definitions'
            for k in ready:
                local = rendered | scope
                rendered[k] = literal_term(pending.pop(k),local,dict.fromkeys(local,'Real'))
        text += [f'def readout{i}{declarations} (x : Fin {len(m.src.state)} → ℝ){input_binder(m.src,"e")} : Fin {len(m.alpha)} → ℝ :=',
                 '  '+vector([rendered[k] if k in rendered else _lean_term(v,scope,function_names) for k,v in m.alpha.items()]), '']
    for i, m in enumerate(genome.observables):
        end = next(j for j, o in enumerate(objects) if o is m.src)
        record = dict(square=m.name, obligation='readout', readout='defined', line_start=len('\n'.join(text).splitlines())+2)
        if not all(records[j]['dynmorc'].startswith('instantiated') for j in range(end)):
            records.append(record | dict(readout='not_checked', line_end=record['line_start']))
            continue
        mapped = {sp.Symbol(k): sp.Symbol(k) for k in objects[0].state | objects[0].env}
        for edge in morphisms[:end]:
            mapped = {sp.Symbol(k): v.subs(mapped, simultaneous=True) for k, v in (edge.alpha | edge.alpha_env).items()}
        scope = names | {k: f'(x {j})' for j, k in enumerate(objects[0].state)} | {k: f'(e {j})' for j, k in enumerate(objects[0].env)}
        value = vector([_lean_term(v.subs(mapped, simultaneous=True), scope, function_names) for v in m.alpha.values()])
        path = fold(lambda x, j: f'{call(f"m{j}")}.alpha ({x})', range(end), 'x')
        environment = fold(lambda e, j: f'{call(f"m{j}")}.alpha_env ({e})', range(end), 'e')
        env_argument = f' ({environment})' if uses_inputs else ''
        definitions = ', '.join([f'readout{i}'] + [v for j in range(end) for v in (f'm_alpha{j}', f'alpha{j}', f'm_env{j}', f'env{j}')])
        text += [f'theorem readout{i}_composition{declarations} (x : Fin {len(objects[0].state)} → ℝ){input_binder(objects[0],"e")} :',
                 f'    {call(f"readout{i}")} ({path}){env_argument} = {value} := by',
                 f'  funext j; fin_cases j <;> simp [{definitions}] <;> {readout_closer}', '']
        for j, other in enumerate(genome.observables):
            common = sorted(m.alpha.keys() & other.alpha.keys())
            for e, edge in enumerate(morphisms):
                if edge.src is not other.src or edge.dst is not m.src or not common:
                    continue
                source_env = " u" if uses_inputs else ""
                target_env = f' ({call(f"m{e}")}.alpha_env u)' if uses_inputs else ""
                left = vector([f'{call(f"readout{j}")} x{source_env} {list(other.alpha).index(k)}' for k in common])
                right = vector([f'{call(f"readout{i}")} ({call(f"m{e}")}.alpha x){target_env} {list(m.alpha).index(k)}' for k in common])
                text += [f'theorem readout{i}_map{e}_{j}{declarations} (x : Fin {len(edge.src.state)} → ℝ){input_binder(edge.src,"u")} :',
                         f'    ({left} : Fin {len(common)} → ℝ) = {right} := by',
                         f'  funext j; fin_cases j <;> simp [readout{i}, readout{j}, m_alpha{e}, alpha{e}, m_env{e}, env{e}] <;> {readout_closer}', '']
        records.append(record | dict(line_end=len('\n'.join(text).splitlines())))
    for i,m in enumerate(morphisms):
        if not m.dst.provenance.get('reduced'):
            continue
        record = dict(obligation='reduction', square=f'reduce_{i}', dynmorc=records[i]['dynmorc'],
                      line_start=len('\n'.join(text).splitlines())+2)
        if records[i].get('reason', '').startswith('unsupported function'):
            records.append(record | dict(reason=records[i]['reason'], line_start=0, line_end=0))
            continue
        target = next(j for j,o in enumerate(objects) if o is m.dst)
        push = m.jacobian * sp.Matrix(list(m.src.f.values()))
        mapped = {sp.Symbol(k): v for k,v in (m.alpha | m.alpha_env).items()}
        expressions = list(m.alpha.values()) + list(push) + [v.subs(mapped, simultaneous=True) for v in m.dst.f.values()]
        divisors = sorted({p.base for v in expressions for p in sp.preorder_traversal(v)
                           if p.is_Pow and p.exp.is_negative and not p.base.is_Number}, key=str)
        scope = names | {k:f'(x {j})' for j,k in enumerate(m.src.state)} | {k:f'(e {j})' for j,k in enumerate(m.src.env)}
        domains = sorted({_lean_term(v, scope, function_names).replace('(x ', '('+at+' ') for v in divisors for at in ['x', "x'"]})
        hypotheses = ''.join(f' (hn{j} : {v} ≠ 0)' for j,v in enumerate(domains))
        text += [f'def push{i}{declarations} (x : Fin {len(m.src.state)} → ℝ) (e : Fin {len(m.src.env)} → ℝ) : Fin {len(m.alpha)} → ℝ :=',
                 '  ' + vector([_lean_term(v, scope, function_names) for v in push]), '',
                 f'theorem reduce_{i}{declarations} (x x\' : Fin {len(m.src.state)} → ℝ) (e : Fin {len(m.src.env)} → ℝ){hypotheses}',
                 f'    (h : {call(f"alpha{i}")} x = {call(f"alpha{i}")} x\') : {call(f"push{i}")} x e = {call(f"push{i}")} x\' e := by',
                 f'  apply reduction_compatible {call(f"alpha{i}")} {call(f"push{i}")} (fun y u => {call(f"obj{target}")}.f y ({call(f"env{i}")} u)) x x\' e ?_ ?_ h',
                 f"  all_goals funext j; fin_cases j <;> simp [push{i}, alpha{i}, env{i}, obj{target}] <;> first | (ring; done) | (ring_nf; simp only [Real.cos_sq'] <;> ring <;> done) | (field_simp <;> ring)", '']
        record['line_end'] = len('\n'.join(text).splitlines())
        records.append(record)
    for i,m in enumerate(morphisms):
        o, groups = m.src, list(m.src.provenance.get('factors', {}).values())
        if len(groups) < 2 or sum(groups, []) != list(o.state) or not records[i]['dynmorc'].startswith('instantiated'): continue
        groups = [groups[0], sum(groups[1:], [])]
        if any(sp.sympify(o.f[k]).free_symbols & set(map(sp.Symbol, set(o.state)-set(group))) for group in groups for k in group): continue
        start = len('\n'.join(text).splitlines())+2
        for j,group in enumerate(groups):
            scope = names | {k:f'(x {n})' for n,k in enumerate(group)} | {k:f'(e {n})' for n,k in enumerate(o.env)}
            dom = ' ∧ '.join(domain_pair(f'x {n}', *o.bounds[k]) for n,k in enumerate(group) if k in o.bounds) or 'True'
            text += [f'abbrev factor{j}{declarations} : DynObjC where\n  n := {len(group)}\n  m := {len(o.env)}\n  f := fun x e => {vector([_lean_term(o.f[k],scope,function_names) for k in group])}\n  dom := fun x => {dom}', f'abbrev unit{j}{declarations} := DynMorC.id {call(f"factor{j}")}', '']
        a,b = call('unit0'),call('unit1')
        left, right = f'({a}.tensor {b}).comp ({a}.tensor {b})', f'({a}.comp {a}).tensor ({b}.comp {b})'
        source = next(j for j,obj in enumerate(objects) if obj is o)
        text += [f'theorem interchange_{i}{declarations} : {left} = {right} := DynMorC.interchange _ _ _ _',
                 f'theorem tensor_domain_{i}{declarations} (x : Fin {len(o.state)} → ℝ) : {call(f"obj{source}")}.dom x ↔ ({call("factor0")}.tensor {call("factor1")}).dom x := by simp [obj{source}, factor0, factor1, DynObjC.tensor, tensorLeft, tensorRight, and_assoc] <;> rfl',
                 f'theorem interchange_insert_{i}{declarations} (x : Fin {len(o.state)} → ℝ) : {call(f"m{i}")}.alpha (({left}).alpha x) = {call(f"m{i}")}.alpha (({right}).alpha x) := congrArg (fun f => {call(f"m{i}")}.alpha (f.alpha x)) {call(f"interchange_{i}")}',
                 f'theorem tensor_field_{i}{declarations} (x : Fin {len(o.state)} → ℝ) (e : Fin {len(o.env)} → ℝ) : {call(f"obj{source}")}.f x e = ({call("factor0")}.tensor {call("factor1")}).f x (Fin.append e e) := by funext j; fin_cases j <;> rfl', '']
        if m.alpha == {k:sp.Symbol(k) for k in o.state} and m.alpha_env == {k:sp.Symbol(k) for k in o.env}:
            text += [f'theorem interchange_stack_{i}{declarations} (x : Fin {len(o.state)} → ℝ) : {call(f"m{i}")}.alpha x = ({left}).alpha x := by rw [m_alpha{i}]; funext j; fin_cases j <;> rfl',
                     f'theorem interchange_env_{i}{declarations} (e : Fin {len(o.env)} → ℝ) : Fin.append ({call(f"m{i}")}.alpha_env e) ({call(f"m{i}")}.alpha_env e) = ({left}).alpha_env (Fin.append e e) := by rw [m_env{i}]; funext j; fin_cases j <;> rfl', '']
        records[i]['interchange'] = dict(obligation='interchange', square=f'interchange_{i}', dynmorc='instantiated', line_start=start, line_end=len('\n'.join(text).splitlines()))
        break
    if any(e.get('edit') == 'connect' and e['argument']['feedback'] for e in genome.lineage):
        records.append(dict(square='projection', dynmorc='not_instantiated', line_start=0, line_end=0,
                            reason='feedback child, the driver field reads a driven state, so no projection onto the driver exists'))
    return '\n'.join(text + ['end Generated', '']), records + map_records
