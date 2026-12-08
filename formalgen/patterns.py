"""Identify the operation and port connections in a diagram edit."""
import sympy as sp


def recognize(lineage):
    if not lineage or 'edit' not in lineage[-1]: return None
    last = lineage[-1]
    if last['edit'] == 'add_term' and last['argument'].get('cross_object'):
        return 'couple'
    if last['edit'] == 'add_object':
        if len(lineage) > 1 and lineage[-2].get('edit') == 'remove_object' and lineage[-2]['site'] == last['site']:
            return 'substitute'
        return 'insert'
    if last['edit'] == 'set_param':
        for entry in reversed(lineage[:-1]):
            if entry.get('edit') == 'add_object' and entry['argument'].get('copy'):
                return 'duplicate_and_diverge'
            if entry.get('edit') != 'set_param': break
        return 'mutate'
    if last['edit'] == 'connect':
        return 'feedback' if last['argument']['feedback'] else 'series'
    return {'rewire': 'crossover', 'remove_object': 'delete', 'remove_term': 'delete'}.get(last['edit'])


def ports(morphism):
    """Name the source states and environment entries the map reads.

    A coordinate carried through unchanged is not a read, so it places no constraint on a join.
    """
    read = lambda maps: set().union(*(sp.sympify(v).free_symbols for k, v in maps.items() if v != sp.Symbol(k)))
    return ([k for k in morphism.src.state if sp.Symbol(k) in read(morphism.alpha)],
            [k for k in morphism.src.env if sp.Symbol(k) in read(morphism.alpha_env)])
