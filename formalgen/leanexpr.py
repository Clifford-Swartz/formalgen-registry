from functools import reduce as fold
import sympy as sp


def _lean_term(e, names, functions):
    e = sp.sympify(e)
    if e.is_Symbol:
        return names[str(e)]
    if e.is_Integer:
        return f'({e} : ℝ)'
    if e.is_Number:
        return f'({e.p} / {e.q} : ℝ)' if e.is_Rational else f'({float(e)} : ℝ)'
    if e == sp.pi:
        return 'Real.pi'
    if e.func == sp.Abs:
        return f'(abs {_lean_term(e.args[0], names, functions)})'
    if e.func in (sp.Add, sp.Mul):
        return '(' + (' + ' if e.func == sp.Add else ' * ').join(_lean_term(a, names, functions) for a in e.args) + ')'
    if e.func == sp.Pow:
        if not e.exp.is_Integer:
            raise ValueError(f'Lean translation supports integer powers only: {e}')
        base = _lean_term(e.base, names, functions)
        if e.exp == -1:
            return f'({base})⁻¹'
        return f'(({base})⁻¹ ^ {-int(e.exp)})' if e.exp < 0 else f'({base} ^ {int(e.exp)})'
    if e.func.__name__ in functions:
        return '(' + functions[e.func.__name__] + ' ' + ' '.join(_lean_term(a, names, functions) for a in e.args) + ')'
    return f'(Real.{"arctan" if e.func == sp.atan else "arccos" if e.func == sp.acos else e.func.__name__} {_lean_term(e.args[0], names, functions)})'


def tangents(m):
    """State-dependent tan nodes of a map, each needing its argument inside (-pi/2, pi/2)."""
    return sorted({v for e in m.alpha.values() for v in sp.preorder_traversal(sp.sympify(e))
                   if v.func == sp.tan and v.free_symbols & set(map(sp.Symbol, m.src.state))}, key=str)


def tan_derivative(h, u):
    """Mathlib differentiates tan to 1 / cos u ^ 2; SymPy writes 1 + tan u ^ 2, equal where cos u != 0."""
    return (f"((Real.hasDerivAt_tan_of_mem_Ioo {h}).congr_deriv (show (1 : ℝ) / Real.cos {u} ^ 2 = 1 + Real.tan {u} ^ 2 by "
            f"rw [← Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo {h}).ne', one_div, inv_inv]))")


def lean_theorems(morphism, nonzero=(), parameter_conditions=()):
    """Preserve actual trajectory equations and division hypotheses."""
    from formalgen.lean_static import _condition
    m = morphism
    states, env = list(m.src.state), list(m.src.env)
    params = sorted(set(m.src.params) | set(m.dst.params))
    names = {k: f'x{i}' for i, k in enumerate(states + env + params)}
    functions = {f['name']: f for o in (m.src, m.dst) for f in o.functions}
    function_names = {name: f'q{i}' for i, name in enumerate(functions)}
    def term(e, at='t'):
        return _lean_term(e, {k: f'({v} {at})' if k in states + env else v for k,v in names.items()}, function_names)
    lines = ['import Prelude', '', 'namespace Generated']
    tans = tangents(m)
    for i, (target, expr) in enumerate(m.alpha.items()):
        domains = [f'(hp{names[k]} : {names[k]} ≠ 0)' for k in nonzero]
        def proof(e):
            e = sp.sympify(e)
            if e.is_Symbol and str(e) in states:
                return 'h' + names[str(e)]
            if not (e.free_symbols & set(sp.symbols(states + env))):
                return f'(hasDerivAt_const t {term(e)})'
            if e.func in (sp.Add, sp.Mul):
                return fold(lambda a, b: f'({a}.{ "add" if e.func == sp.Add else "mul"} {b})', map(proof, e.args))
            if e.func == sp.Pow:
                p = proof(e.base)
                if e.exp < 0:
                    h = f'hn{len(domains)}'
                    domains.append(f'({h} : {term(e.base)} ≠ 0)')
                    return f'({p}.inv {h})' if e.exp == -1 else f'(({p}.inv {h}).pow {-int(e.exp)})'
                return f'({p}.pow {int(e.exp)})'
            if e.func == sp.tan:
                return f'({tan_derivative(f"hT{tans.index(e)}", term(e.args[0]))}.comp t {proof(e.args[0])})'
            return f'({proof(e.args[0])}.{"arctan" if e.func == sp.atan else e.func.__name__})'
        certificate = proof(expr)
        scope = names | {k:f'({names[k]} t)' for k in states+env} | {k:term(v) for k,v in (m.alpha | m.alpha_env).items()}
        rate_term = _lean_term(m.dst.f[target], scope, function_names)
        args = ' '.join(names[k] for k in states + env)
        constants = ' '.join(names[k] for k in params)
        declarations = ''.join(f' ({function_names[k]} : ' + ' → '.join(['ℝ']*(len(f['args'])+1)) + ')'
                               for k, f in functions.items())
        declarations += ''.join(f' (hpc{j} : {_condition(c, names, dict.fromkeys(names, "Real"))})' for j,c in enumerate(parameter_conditions))
        lines += [f'theorem sim_{i} ({args} : ℝ → ℝ)' + (f' ({constants} : ℝ)' if constants else '') + declarations + ' (t : ℝ)']
        lines += [f'    (h{names[k]} : HasDerivAt {names[k]} {term(m.src.f[k])} t)' for k in states if sp.Symbol(k) in sp.sympify(expr).free_symbols]
        lines += ['    ' + d for d in domains]
        lines += [f'    (hT{a} : {term(v.args[0])} ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))' for a, v in enumerate(tans)]
        nonzero_facts = ', '.join(['Real.pi_ne_zero'] + ['hp'+names[k] for k in nonzero]
                                 + [f'hn{j}' for j in range(len(nonzero), len(domains))])
        # The mapped target field reads arctan of a mapped tan u, which equals u only on the principal branch.
        mapped = {sp.Symbol(k): v for k, v in (m.alpha | m.alpha_env).items()}
        inverses = {v: v.args[0].subs(mapped, simultaneous=True) for v in sp.preorder_traversal(m.dst.f[target]) if v.func == sp.atan}
        inverses = [(v, tans.index(u)) for v, u in inverses.items() if u in tans]
        branch = [f'  have hA{b} : {_lean_term(v, scope, function_names)} = {term(tans[a].args[0])} := by '
                  f'convert Real.arctan_tan hT{a}.1 hT{a}.2 using 2 <;> first | (ring; done) | (field_simp [{nonzero_facts}] <;> ring)'
                  for b, (v, a) in enumerate(inverses)]
        branch += [f"  rw [{', '.join(f'hA{b}' for b in range(len(inverses)))}]"] if inverses else []
        rational = (f"(simp only [neg_mul, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, "
                    f"← sub_eq_add_neg] at *; field_simp [{nonzero_facts}] <;> ring; done)")
        close = f'exact {certificate}' if str(expr) in states and rate_term == term(m.src.f[str(expr)]) else (
            f"convert {certificate} using 1 <;> first | (ring; done) | {rational} | (ring_nf; simp only [Real.cos_sq'] <;> ring <;> done)")
        # field_simp can leave sums of inverse products; this normalization closes them.
        lines += [f'    : HasDerivAt (fun r => {term(expr, "r")}) {rate_term} t := by'] + branch + [f'  {close}',
                  '  all_goals try (simp only [← add_mul, mul_inv_rev]; ring)', '']
    return '\n'.join(lines + ['end Generated', ''])
