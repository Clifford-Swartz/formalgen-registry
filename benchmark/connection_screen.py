"""Build the knowledge graph, its typed links, and the compositional graph from the recorded interfaces.

It proposes a link when a donor output and a recipient input name the same quantity or two related quantities,
keeps the links with equal quantity, dimension, and carrier, and then checks that every recipient input is bound
and that the linear domains of the two objects can hold together. This is the connection screen of the
FormalGen paper (Methods, "Graph construction and comparison", and Supplementary Methods, section 4.1).
The records in benchmark/interfaces are the two parents of the worked example. Add your own records there.

Needs z3-solver 5.1.0. Run from the checkout root with `python benchmark/connection_screen.py`.
Results go to results/connection_screen.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
import re
import z3

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'benchmark/interfaces'
OUT = ROOT/'results/connection_screen'
d = json.loads((DATA/'interfaces.json').read_text())
aliases = json.loads((DATA/'aliases.json').read_text())    # quantity labels that name one concept
canonical = lambda label: aliases.get(label, re.sub(r'[^a-z0-9]+', '_', label.removeprefix('other: ').lower()).strip('_'))
concept = lambda port: canonical(port['kind'])
port_id = lambda obj, f: 'port:'+obj+'|'+f
kg_nodes, facts, instances = {}, [], {}
for obj, node in d['nodes'].items():
    owner = node['owner']
    kg_nodes['mechanism:'+owner] = {'kind': 'mechanism', 'label': owner, 'mutation': node['mutation']}
    kg_nodes['object:'+obj] = {'kind': 'object', 'label': node['object']['name'], 'owner': owner, 'changed': node['changed']}
    facts.append({'source': 'mechanism:'+owner, 'relation': 'has_object', 'target': 'object:'+obj,
                  'evidence': 'benchmark/interfaces/interfaces.json#/nodes/'+obj})
    for f in sorted(set(d['incoming'][obj]) | set(d['outgoing'][obj])):
        p = (d['incoming'][obj] | d['outgoing'][obj])[f]
        pid, cid = port_id(obj, f), 'concept:'+concept(p)
        instances[pid] = p | {'object': obj, 'field': f, 'owner': owner, 'concept': concept(p)}
        kg_nodes[pid] = {'kind': 'port', 'label': f, 'owner': owner, 'object': obj,
                         'concept': concept(p), 'raw_kind': p['kind'], 'unit': p['unit'], 'carrier': p['carrier']}
        kg_nodes[cid] = {'kind': 'concept', 'label': concept(p).replace('_', ' ')}
        evidence = 'benchmark/interfaces/interfaces.json#/'+('incoming' if f in d['incoming'][obj] else 'outgoing')+'/'+obj+'/'+f
        facts.extend([{'source': 'object:'+obj, 'relation': 'has_port', 'target': pid, 'evidence': evidence},
                      {'source': pid, 'relation': 'denotes', 'target': cid, 'evidence': evidence}])

relations = defaultdict(list)
for i, m in enumerate(d['maps']):
    a, b, rec = m['source'], m['target'], m['record']
    owner = d['nodes'][a]['owner']
    mid = 'map:'+owner+':'+m['name']
    kg_nodes[mid] = {'kind': 'map', 'label': m['name'], 'owner': owner}
    evidence = f'benchmark/interfaces/interfaces.json#/maps/{i}/record'
    facts.extend([{'source': mid, 'relation': 'has_source_object', 'target': 'object:'+a, 'evidence': evidence},
                  {'source': mid, 'relation': 'has_target_object', 'target': 'object:'+b, 'evidence': evidence}])
    rules = rec.get('assignments') or rec.get('alpha') or {}
    dependencies = []
    if rules:
        for g, expression in rules.items():
            if str(expression).strip() == g:
                continue
            used = {n.id for n in ast.walk(ast.parse(str(expression).replace('^', '**'), mode='eval')) if isinstance(n, ast.Name)}
            for f in sorted(used & set(d['incoming'][a])):
                dependencies.append((f, g, 'enters_expression_for', str(expression)))
    else:
        # A declared relation couples bundles; this does not assert pairwise causality.
        dependencies = [(f, g, 'input_to_relation_writing', rec['relation']) for f in rec['reads'] for g in rec['writes']]
    read, written = set(), set()
    for f, g, relation, expression in dependencies:
        src, dst = port_id(a, f), port_id(b, g)
        read.add(src); written.add(dst)
        fact = {'source': src, 'relation': relation, 'target': dst, 'map': mid,
                'evidence': evidence, 'expression_or_relation': expression,
                'source_concept': instances[src]['concept'], 'target_concept': instances[dst]['concept']}
        fact['id'] = 'dependency:'+str(len(facts))
        facts.append(fact)
        relations[(fact['source_concept'], fact['target_concept'])].append(fact['id'])
    for pid in sorted(read):
        facts.append({'source': mid, 'relation': 'reads', 'target': pid, 'evidence': evidence})
    # Constant expressions still write a declared output.
    for g, expression in rules.items():
        if str(expression).strip() != g:
            written.add(port_id(b, g))
    for pid in sorted(written):
        facts.append({'source': mid, 'relation': 'writes', 'target': pid, 'evidence': evidence})
for i, e in enumerate(d['port_wires']):
    for f in e['fields']:
        facts.append({'source': port_id(e['source'], f), 'relation': 'same_declared_field',
                      'target': port_id(e['target'], f), 'evidence': f'benchmark/interfaces/interfaces.json#/port_wires/{i}'})
assert all(e['source'] in kg_nodes and e['target'] in kg_nodes for e in facts)

neighbors = defaultdict(set)
for a, b in relations:
    neighbors[a].add(b)
two = {a: neighbors[a] | {c for b in neighbors[a] for c in neighbors[b]} for a in list(neighbors)}
records, totals = [], Counter()
parent_pairs = {stage: set() for stage in ['kg', 'typed']}
for a, b in itertools.product(sorted(d['nodes']), repeat=2):
    if d['nodes'][a]['owner'] == d['nodes'][b]['owner'] or not d['outgoing'][a] or not d['incoming'][b]:
        continue
    proposed, typed, same = [], [], []
    categories = Counter()
    for f, g in itertools.product(d['outgoing'][a], d['incoming'][b]):
        p, q = d['outgoing'][a][f], d['incoming'][b][g]
        ca, cb = concept(p), concept(q)
        equal = ca == cb
        totals['two_relation_queries'] += equal or cb in two.get(ca, set())
        if not equal and (ca, cb) not in relations:
            continue
        proposed.append([f, g])
        if equal:
            same.append([f, g])
        status = ('requires_intervening_map' if not equal else 'dimension_mismatch' if p['dimension'] != q['dimension']
                  else 'carrier_mismatch' if p['carrier'] != q['carrier'] else 'typed')
        categories[status] += 1
        if status == 'typed':
            typed.append([f, g])
    if not proposed:
        continue
    pair = (d['nodes'][a]['owner'], d['nodes'][b]['owner'])
    for stage, wires in [('kg', proposed), ('typed', typed)]:
        totals[stage+'_port_queries'] += len(wires)
        totals[stage+'_interface_pairs'] += bool(wires)
        if wires:
            parent_pairs[stage].add(pair)
    totals['same_concept_queries'] += len(same)
    totals.update(categories)
    records.append({'source': a, 'target': b, 'counts': {'kg': len(proposed), 'typed': len(typed)},
                    'kg_wires': proposed, 'typed_wires': typed, 'classification': dict(categories)})

concept_table = []
for c in sorted({p['concept'] for p in instances.values()}):
    members = {pid: p for pid, p in instances.items() if p['concept'] == c}
    concept_table.append({'id': c, 'label': c.replace('_', ' '), 'raw_quantity_labels': sorted({p['kind'] for p in members.values()}),
                          'field_aliases': sorted({p['field'] for p in members.values()}), 'port_instances': sorted(members)})
owners = {n['owner']: n['mutation'] for n in d['nodes'].values()}
summary = {'mechanisms': len(owners), 'current_compositions': sum(not m for m in owners.values()), 'registered_mutations': sum(owners.values()),
           'object_instances': len(d['nodes']), 'recorded_maps': len(d['maps']), 'recorded_port_wires': len(d['port_wires'])}
summary.update({'kg_nodes': len(kg_nodes), 'kg_node_kinds': dict(Counter(n['kind'] for n in kg_nodes.values())),
                'kg_facts': len(facts), 'kg_relation_kinds': dict(Counter(e['relation'] for e in facts)),
                'canonical_concepts': len(concept_table), 'directed_concept_relations': len(relations), 'counts': dict(totals),
                'mechanism_pairs': {s: len(p) for s, p in parent_pairs.items()},
                'normalization': 'Canonical quantity annotations merge field aliases. Labels listed in aliases.json are synonyms. Object and port instances, original labels, roles, domains, units and carrier types remain separate.',
                'proposal_rule': 'A donor output and recipient read input in different mechanisms are proposed when they denote the same concept or their concepts have one directed relation supported by a recorded equation dependency or declared physical relation. Longer paths are excluded. Zero- and two-relation counts are reported for sensitivity.',
                'composition_screen': 'Direct wires require the same canonical quantity, equal SI exponents and equal scalar/history/event carrier type. Standard unit conversions remain explicit. Proposals spanning distinct concepts need an intervening map and are unresolved adapter opportunities.',
                'scope': 'Deterministic knowledge graph extracted from the supplied mechanism records. It compares relation-based proposals with direct interface typing.',
                'source_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in [DATA/'interfaces.json', DATA/'models.json', DATA/'aliases.json', Path(__file__)]}})
OUT.mkdir(parents=True, exist_ok=True)
for name, data in [('graph', {'nodes': kg_nodes, 'edges': facts}), ('concepts', concept_table),
                   ('relations', [{'source': a, 'target': b, 'witnesses': ids} for (a, b), ids in sorted(relations.items())]),
                   ('connections', records), ('summary', summary)]:
    (OUT/(name+'.json')).write_text(json.dumps(data, indent=1)+'\n')

# Input completeness and scalar-domain exclusions for every proposed link.
q=records
g={'nodes':kg_nodes}
models=json.loads((DATA/'models.json').read_text())


def affine(n,fixed):
    if isinstance(n,ast.Constant):return {'':F(str(n.value))}
    if isinstance(n,ast.Name):return None if n.id=='pi' else {'':fixed[n.id]} if n.id in fixed else {n.id:F(1)}
    if isinstance(n,ast.UnaryOp):
        a=affine(n.operand,fixed)
        return None if a is None else {k:(-v if isinstance(n.op,ast.USub) else v) for k,v in a.items()}
    if not isinstance(n,ast.BinOp):return None
    a,b=affine(n.left,fixed),affine(n.right,fixed)
    if a is None or b is None:return None
    a={k:v for k,v in a.items() if v};b={k:v for k,v in b.items() if v}
    if isinstance(n.op,(ast.Add,ast.Sub)):
        sign=-1 if isinstance(n.op,ast.Sub) else 1
        return {k:a.get(k,F(0))+sign*b.get(k,F(0)) for k in a.keys()|b.keys() if a.get(k,F(0))+sign*b.get(k,F(0))}
    if isinstance(n.op,ast.Mult):
        if a.keys()-{''} and b.keys()-{''}:return None
        variable,constant=(a,b) if a.keys()-{''} else (b,a)
        return {k:v*constant.get('',F(0)) for k,v in variable.items() if v*constant.get('',F(0))}
    if isinstance(n.op,ast.Div):
        if b.keys()-{''} or not b.get('',0):return None
        return {k:v/b[''] for k,v in a.items()}
    if isinstance(n.op,ast.Pow) and not b.keys()-{''}:
        power=b.get('',F(0))
        if power==0:return {'':F(1)}
        if power==1:return a
        if not a.keys()-{''} and power.denominator==1 and (a.get('',F(0)) or power>0):return {'':a.get('',F(0))**int(power)}
    return None


def linear(c,fixed):
    n=ast.parse(c.replace('^','**'),mode='eval').body
    a=affine(ast.BinOp(left=n.left,op=ast.Sub(),right=n.comparators[0]),fixed)
    return None if a is None else (a,type(n.ops[0]).__name__)


def bounds(record):
    return [f'{f} {op} ({v})' for f,p in record.get('bounds',{}).items() for op,v in zip(['>=','<='],p) if str(v) not in ['inf','+inf','-inf']]

fixed_by_owner={}
for owner,m in models.items():
    if not any(n['owner']==owner and 'fields' in n['object'] for n in d['nodes'].values()):
        fixed_by_owner[owner]={}
        continue
    fixed={}
    conditions=m.get('conditions',[])+bounds({'bounds':{k:v.get('bounds',[]) for k,v in m['params'].items()}})
    while True:
        before=dict(fixed)
        for c in conditions:
            r=linear(c,fixed)
            if r is None:continue
            a,op=r;unknown=a.keys()-{''}
            if op=='Eq' and len(unknown)==1:
                name=next(iter(unknown));fixed[name]=-a.get('',F(0))/a[name]
        if fixed==before:break
    fixed_by_owner[owner]=fixed

used=defaultdict(set)
for e in q:
    for f,h in e['typed_wires']:
        used[e['source']].add(f);used[e['target']].add(h)
intervals={};domain_records={}
for oi,(obj,fields) in enumerate(sorted(used.items())):
    node=d['nodes'][obj];o=node['object'];m=models[node['owner']];fixed=fixed_by_owner[node['owner']]
    if 'fields' not in o:
        for f in fields:intervals[obj+'|'+f]={'lower':None,'upper':None,'lower_open':False,'upper_open':False,'status':'port_domain_not_exposed'}
        continue
    expressions=m.get('conditions',[])+bounds({'bounds':{k:v.get('bounds',[]) for k,v in m['params'].items()}})+o.get('conditions',[])+bounds(o)
    accepted=[];omitted=[]
    for c in expressions:
        r=linear(c,fixed)
        if r is None:omitted.append(c)
        else:accepted.append((c,r))
    names=set(o['fields'])|set(m['params'])
    variables={n:z3.Real(n) for n in names}
    constraints=[]
    for c,(a,op) in accepted:
        term=sum((z3.RealVal(str(v))*(variables[n] if n else 1) for n,v in a.items()),z3.RealVal(0))
        constraints.append({'Eq':term==0,'NotEq':term!=0,'Lt':term<0,'LtE':term<=0,'Gt':term>0,'GtE':term>=0}[op])
    domain_records[obj]={'retained_constraints':[c for c,r in accepted],'omitted_nonlinear_constraints':omitted,'fixed_parameters':{k:str(v) for k,v in fixed.items()}}
    for f in sorted(fields):
        result={'status':'linear_outer_projection'}
        for side in ['lower','upper']:
            opt=z3.Optimize();opt.add(*constraints)
            h=opt.minimize(variables[f]) if side=='lower' else opt.maximize(variables[f])
            assert opt.check()==z3.sat,obj
            values=h.lower_values() if side=='lower' else h.upper_values()
            result[side]=None if values[0].as_long() else str(values[1])
            result[side+'_open']=bool(F(str(values[2])))
        intervals[obj+'|'+f]=result
    if oi%50==0:print('projected objects',oi,flush=True)


def disjoint(a,b):
    for left,right in [(a,b),(b,a)]:
        if left['upper'] is not None and right['lower'] is not None:
            x,y=F(left['upper']),F(right['lower'])
            if x<y or x==y and (left['upper_open'] or right['lower_open']):return True
    return False


field_counts=Counter();object_counts=Counter();objects=[];fields=[];concept_counts=defaultdict(Counter)
for e in q:
    src,dst=e['source'],e['target'];n=len(d['incoming'][dst])
    covered={h for f,h in e['typed_wires']};surviving=set();excluded=[]
    for f,h in e['typed_wires']:
        a,b=intervals[src+'|'+f],intervals[dst+'|'+h]
        status='domain_not_exposed' if a['status']=='port_domain_not_exposed' or b['status']=='port_domain_not_exposed' else 'disjoint_outer_domains' if disjoint(a,b) else 'overlap_unresolved'
        field_counts[status]+=1
        concept=g['nodes']['port:'+src+'|'+f]['concept'];concept_counts[concept][status]+=1
        fields.append({'source':src,'output':f,'target':dst,'input':h,'concept':concept,'status':status})
        if status=='disjoint_outer_domains':excluded.append([f,h])
        else:surviving.add(h)
    stage='no_typed_match' if not covered else 'partial_input_coverage' if len(covered)<n else 'all_input_types_covered'
    object_counts[stage]+=1
    if covered:object_counts['typed_object_pairs']+=1
    if covered and not surviving:object_counts['all_typed_fields_domain_excluded']+=1
    if len(covered)==n and len(surviving)<n:object_counts['complete_type_coverage_broken_by_domains']+=1
    objects.append({'source':src,'target':dst,'read_inputs':n,'typed_covered_inputs':len(covered),
                    'inputs_after_domain_exclusions':len(surviving),'status':stage,'excluded_wires':excluded,
                    'kg_fields':e['counts']['kg'],'typed_fields':e['counts']['typed']})
# Joint linear contracts quantify all candidate bindings, without choosing a wiring in advance.
linear_contracts={}
for obj,record in domain_records.items():
    fixed={k:F(v) for k,v in record['fixed_parameters'].items()};clauses=[]
    for c in record['retained_constraints']:
        coefficients,op=linear(c,fixed)
        term=sum((z3.RealVal(str(v))*(z3.Real(obj+'|'+n) if n else 1) for n,v in coefficients.items()),z3.RealVal(0))
        clauses.append({'Eq':term==0,'NotEq':term!=0,'Lt':term<0,'LtE':term<=0,'Gt':term>0,'GtE':term>=0}[op])
    linear_contracts[obj]=clauses
lookup={(e['source'],e['target']):e for e in q}
joint_counts=Counter();joint=[]
for pair in objects:
    if pair['status']!='all_input_types_covered':continue
    src,dst=pair['source'],pair['target']
    if src not in linear_contracts or dst not in linear_contracts:status='domain_not_exposed'
    elif pair['inputs_after_domain_exclusions']<pair['read_inputs']:status='marginal_domain_exclusion'
    else:
        solver=z3.SolverFor('QF_LRA');solver.add(*linear_contracts[src],*linear_contracts[dst])
        wires=lookup[src,dst]['typed_wires']
        for h in d['incoming'][dst]:
            solver.add(z3.Or([z3.Real(src+'|'+f)==z3.Real(dst+'|'+h) for f,g_ in wires if g_==h]))
        verdict=solver.check();assert verdict!=z3.unknown
        status='joint_linear_exclusion' if verdict==z3.unsat else 'linear_relaxation_feasible'
    joint_counts[status]+=1
    joint.append({'source':src,'target':dst,'status':status})
paths=['benchmark/interfaces/interfaces.json','benchmark/interfaces/models.json',str(Path(__file__).relative_to(ROOT))]
screen={'joint_type_complete_pairs':dict(joint_counts),'object_pairs':dict(object_counts),'typed_field_pairs':dict(field_counts),'by_quantity':{k:dict(v) for k,v in concept_counts.items()},
         'projected_ports':len(intervals),'objects_with_linear_domains':len(domain_records),
         'scope':'Exact rational linear outer projections of declared object and parameter domains. Fixed parameters follow recorded equalities. Nonlinear conditions are omitted explicitly. Disjoint outer projections exclude identity transfers. Overlap does not prove a feasible state, a total map, input-bundle closure, loading compatibility or experimental applicability.',
         'sources_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
for name,data in [('screen',screen),('object_pairs',objects),('field_pairs',fields),('intervals',intervals),('domains',domain_records),('joint_pairs',joint)]:
    (OUT/(name+'.json')).write_text(json.dumps(data,indent=1)+'\n')

# Fate of every proposed link between objects of the source compositions. Mutations contribute relations only.
own={n for n,v in d['nodes'].items() if not v['mutation']}
between=[p for p in objects if p['source'] in own and p['target'] in own]
fate=Counter(p['status'] for p in between)
checked=Counter(p['status'] for p in joint if p['source'] in own and p['target'] in own)
tally={'mechanisms':len({d['nodes'][n]['owner'] for n in own}),'objects':len(own),'proposed_object_pairs':len(between),
       'no_matching_field_signature':fate['no_typed_match'],'unbound_recipient_inputs':fate['partial_input_coverage'],
       'excluded_by_individual_bounds':checked['marginal_domain_exclusion'],'excluded_by_joint_constraints':checked['joint_linear_exclusion'],
       'no_declared_domain':checked['domain_not_exposed'],'compositional_graph_links':checked['linear_relaxation_feasible']}
(OUT/'tally.json').write_text(json.dumps(tally,indent=1)+'\n')
print(json.dumps(tally,indent=1))
