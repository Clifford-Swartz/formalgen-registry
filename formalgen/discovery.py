"""Edit a mechanism diagram and check which parent maps and domains changed."""
from copy import deepcopy


def compare_outputs(values, pairs):
    """Compare the declared endpoints of one accepted design at fixed inputs."""
    return {name: dict(before=values[a], after=values[b],
                       difference=values[b]-values[a], ratio=values[b]/values[a])
            for name, (a, b) in pairs.items()}


def apply_edit(parent, edit, replacement, objects, params, conditions):
    """Replace a path segment and propagate the explicitly supplied object domains."""
    before, after, _, _ = edit_boundaries(parent, edit)
    original = parent['records']['candidate']
    maps = {m['name']: deepcopy(m) for m in original['maps']}
    maps.update({m['name']: deepcopy(m) for m in replacement})
    path = before + [m['name'] for m in replacement] + after
    domains = {o['name']: deepcopy(o) for o in original['objects']}
    domains.update({o['name']: deepcopy(o) for o in objects})
    order = [maps[path[0]]['src']] + [maps[n]['dst'] for n in path]
    return dict(objects=[domains[n] for n in order], maps=[maps[n] for n in path], path=path,
                params=deepcopy(original['params']) | deepcopy(params), conditions=conditions, routes=[])

def edit_boundaries(parent, edit):
    """Locate the parent map to replace or the terminal object to extend."""
    original = parent['records']['candidate']
    assert parent['manifest']['representation'] == 'static_maps', 'This edit requires a static parent'
    old = {m['name']: m for m in original['maps']}
    path = original['path']
    assert set(edit) in ({'parent', 'replace'}, {'parent', 'attach'},
        {'parent', 'substitute', 'changes'}, {'parent', 'substitute', 'changes', 'donor'}), 'Name one edit operation'
    if 'attach' in edit:
        assert edit['attach'] == old[path[-1]]['dst'], 'Attachment must use the terminal interface'
        return path, [], edit['attach'], None
    replacement = edit.get('substitute', edit.get('replace'))
    assert len(replacement) == 1, 'Replace one parent map in this experiment'
    replaced = replacement[0]
    assert replaced in path, 'Unknown parent map'
    at = path.index(replaced)
    return path[:at], path[at+1:], old[replaced]['src'], old[replaced]['dst']

def edit_parents(edit):
    """Return the recipient and donor identifiers named by the edit."""
    names = [edit['parent']]
    if 'donor' in edit:
        assert set(edit['donor']) in ({'parent', 'maps'}, {'parent', 'maps', 'context'}) and edit['donor']['maps']
        if 'context' in edit['donor']:
            assert isinstance(edit['donor']['context'], dict) and edit['donor']['context'], 'Declare nonempty context fields'
        assert edit['donor']['parent'] != edit['parent'], 'Crossover requires distinct parents'
        names.append(edit['donor']['parent'])
    return names

def check_diagram_edit(parent, candidate, edit, donor=None):
    """Check map connections and compare retained equations and domains with the parents."""
    from formalgen import composition as c
    edit_parents(edit)
    original = parent['records']['candidate']
    old = {m['name']: m for m in original['maps']}
    before, after, source, target = edit_boundaries(parent, edit)
    at = len(before)
    route = candidate['path']
    assert route[:at] == before and (not after or route[-len(after):] == after), 'Retained route changed'
    inserted = route[at:len(route)-len(after)]
    substitution = 'substitute' in edit
    assert len(inserted) >= (1 if target is None or substitution else 2), 'Expose the added mechanism as an explicit path'
    maps = {m['name']: m for m in candidate['maps']}
    assert len(maps) == len(candidate['maps']) and set(maps) == set(route) and len(route) == len(set(route)), 'Unused or duplicate maps'
    objects = {o['name']: o for o in candidate['objects']}
    assert len(objects) == len(candidate['objects']), 'Duplicate object'
    if substitution:
        changes = edit['changes']
        assert set(changes) == {'objects', 'maps', 'params', 'conditions'}, 'Declare the substitution dependencies'
        assert all(len(v) == len(set(v)) for v in changes.values()), 'Duplicate change declaration'
        assert {o['name'] for o in original['objects']} <= objects.keys(), 'Missing parent interface'
        assert original['params'].keys() <= candidate['params'].keys(), 'Missing reference parameter'
        actual = dict(objects={o['name'] for o in original['objects'] if objects[o['name']] != o},
            maps={n for n in before+after if maps[n] != old[n]},
            params={n for n,v in original['params'].items() if candidate['params'][n] != v},
            conditions=set(original['conditions']) ^ set(candidate['conditions']))
        assert actual == {k:set(v) for k,v in changes.items()}, 'Undeclared or unused substitution change'
        assert candidate != original, 'Substitution must change the child'
    else:
        assert all(maps[name] == old[name] for name in before+after), 'Retained parent map changed'
        assert all(objects.get(o['name']) == o for o in original['objects']), 'Retained parent object changed'
        assert all(candidate['params'].get(name) == value for name, value in original['params'].items()), 'Retained parameter changed'
        assert set(original['conditions']) <= set(candidate['conditions']), 'Parent regime weakened'
    assert all(m['src'] in objects and m['dst'] in objects for m in maps.values()), 'Unknown route object'
    assert all(maps[a]['dst'] == maps[b]['src'] for a,b in zip(route, route[1:])), 'Disconnected child route'
    added = set(objects)-{o['name'] for o in original['objects']}
    assert added or substitution, 'The edit needs an explicit new object'
    visited = {source}
    for name in inserted:
        arrow = maps[name]
        assert arrow['src'] == source and arrow['dst'] in objects, 'Incompatible edit port'
        source = arrow['dst']
        visited.add(source)
    if target is not None:
        assert source == target, 'Replacement must return to the original interface'
    else:
        assert source in added, 'Attachment must expose a new output interface'
    assert added <= visited, 'Unused added component'
    receipt = dict(kind='static_path_replacement' if target is not None else 'static_interface_attachment', parent_id=parent['manifest']['id'],
        parent_candidate_sha256=c.digest(original), candidate_sha256=c.digest(candidate),
        edit_sha256=c.digest(edit), replaced=edit.get('replace', []), inserted=inserted,
        added_objects=sorted(added), retained_maps=before+after,
        scope='Typed structural check. Physical mechanism and added behavior need separate review.')
    if target is None:
        receipt['attached_interface'] = edit['attach']
    if substitution:
        receipt.update(kind='static_component_substitution', replaced=edit['substitute'],
            changed_records=changes, retained_maps=[n for n in before+after if n not in changes['maps']],
            scope='Declared typed substitution. Changed laws, dependent domains, restoration and behavior require source review and full Lean verification.')
    if 'donor' in edit:
        assert donor is not None and donor['manifest']['representation'] == 'static_maps', 'Missing static donor'
        source = donor['records']['candidate']
        inherited = edit['donor']['maps']
        assert inherited[0] in source['path'], 'Unknown donor map'
        at = source['path'].index(inherited[0])
        assert source['path'][at:at+len(inherited)] == inherited, 'Donor block must be contiguous'
        assert inherited[0] in inserted, 'Donor block is missing'
        start = inserted.index(inherited[0])
        assert inserted[start:start+len(inherited)] == inherited, 'Donor block is missing or reordered'
        donor_maps = {m['name']:m for m in source['maps']}
        ports = {donor_maps[n][key] for n in inherited for key in ('src','dst')}
        assert ports <= objects.keys(), 'Missing donor interface'
        context = edit['donor'].get('context')
        if context is None:
            assert all(maps[n] == donor_maps[n] for n in inherited), 'Donor map changed'
            assert all(objects.get(o['name']) == o for o in source['objects'] if o['name'] in ports), 'Donor interface changed'
        else:
            for obj in (o for o in source['objects'] if o['name'] in ports):
                lifted = objects[obj['name']]
                assert not set(context) & obj['fields'].keys(), 'Context collides with donor fields'
                assert lifted['fields'] == obj['fields'] | context, 'Lifted donor fields changed'
                assert set(obj['conditions']) <= set(lifted['conditions']), 'Donor predicate removed'
                assert {k:v for k,v in lifted.items() if k not in {'fields','conditions'}} == {
                    k:v for k,v in obj.items() if k not in {'fields','conditions'}}, 'Donor object metadata changed'
            for name in inherited:
                expected = donor_maps[name] | dict(assignments=donor_maps[name]['assignments'] | {n:n for n in context})
                assert maps[name] == expected, 'Product lift changed a donor law or context identity'
            receipt['donor_context'] = context
        assert all(candidate['params'].get(n) == v for n,v in source['params'].items()), 'Donor parameter changed'
        assert set(source['conditions']) <= set(candidate['conditions']), 'Donor regime weakened'
        receipt.update(kind='static_parent_crossover', donor_id=donor['manifest']['id'],
            donor_candidate_sha256=c.digest(source), inherited_donor_maps=inherited)
    return receipt
