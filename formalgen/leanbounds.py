import sympy as sp
from formalgen.leanexpr import _lean_term


def trig_facts(expr, source, scope, functions):
    """Expose trig bounds and products needed by polynomial interval proofs."""
    trig = sorted({v for v in sp.preorder_traversal(expr) if v.func in (sp.sin,sp.cos)}, key=str)
    coefficients = expr.xreplace({v:sp.Dummy() for v in trig}).free_symbols
    lines, names, identities = [], [], set()
    for a,v in enumerate(trig):
        arg, value = [_lean_term(e, scope, functions) for e in (v.args[0],v)]
        lines += [f'have ht{a}l := Real.neg_one_le_{v.func.__name__} {arg}',
                  f'have ht{a}u := Real.{v.func.__name__}_le_one {arg}']
        names += [f'ht{a}{s}' for s in ['l','u']]
        if arg not in identities:
            lines.append(f'have ht{a}s := Real.sin_sq_add_cos_sq {arg}')
            names.append(f'ht{a}s'); identities.add(arg)
        terms = [(f'({value}^2)',f'sq_nonneg {value}')] if expr.has(v**2) else [
            (f'({value}+1)',f'by linarith only [ht{a}l]'),(f'(1-{value})',f'by linarith only [ht{a}u]')]
        for j,k in enumerate(source.state):
            if k not in source.bounds or sp.Symbol(k) not in coefficients: continue
            lo,hi = [_lean_term(sp.Rational(str(b)),{}, {}) for b in source.bounds[k]]
            x = scope[k]
            for side,delta in [('l',f'({x} - {lo})'),('u',f'({hi} - {x})')]:
                for b,(term,proof) in enumerate(terms):
                    name = f'ht{a}x{j}{side}{b}'
                    lines.append(f'have {name} : 0 ≤ {delta} * {term} := mul_nonneg (by linarith only [h{side}{j}]) ({proof})')
                    names.append(name)
    return lines,names
