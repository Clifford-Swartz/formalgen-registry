"""String diagrams of compositions and mutations, their equation sheets, and genome graphs.

Static diagrams draw fields as wires and maps as boxes named by the quantity they compute.
Disjoint input groups give stacked coordinate computations. Joint domain constraints remain
attached to the full object. Columns are maps in composition order.
"""
from dataclasses import asdict, is_dataclass
from html import escape
from pathlib import Path
from textwrap import wrap
import subprocess
import json
import re
import hashlib
import matplotlib.colors as mc
import networkx as nx
import numpy as np
import sympy as sp
from matplotlib.patches import FancyBboxPatch, PathPatch
from matplotlib.path import Path as MPath
from formalgen import plotting as kit
def to_json(genome):
    """Export boxes, typed ports, maps, holes and edit provenance as plain data."""
    boxes, wires, holes, squares = [], [], [], []

    def box(obj, key, row, index, study, incoming, lineage):
        ports = [dict(id=kind+'_'+symbol, symbol=symbol, quantity=obj.quantities.get(symbol, symbol),
                      unit=unit, direction=direction, kind=kind)
                 for kind, direction, entries in [('env', 'input', obj.env), ('state', 'output', obj.state)]
                 for symbol, unit in entries.items()]
        ports += [dict(p, id='map_'+p['symbol'], direction='input', kind='map')
                  for p in ports if p['kind'] == 'state']
        members = [dict(id=key+'_'+str(i), name=name, states=states,
                        parameters={k: v for k, v in obj.params.items()
                                    if k.endswith('_'+name) or k in obj.provenance.get('template', obj).params})
                   for i, (name, states) in enumerate(obj.provenance.get('factors', {}).items())]
        fills = [entry for entry in lineage if entry.get('object') == obj.name and 'rung' in entry]
        boxes.append(dict(id=key, row=row, index=index, name=obj.name, scale=obj.scale,
                          state=obj.state, env=obj.env, laws=obj.f, parameters=obj.params,
                          functions=obj.functions, bounds=obj.bounds, quantities=obj.quantities,
                          provenance=obj.provenance, fills=fills, ports=ports, members=members))
        supplied = set(study.get('step', {})) | {k for m in incoming for k in m.alpha_env}
        for p in ports:
            if p['kind'] == 'env' and p['symbol'] not in supplied:
                holes.append(dict(kind='open_leg', box=key, port=p['id'],
                                  signature={k: p[k] for k in ['symbol', 'quantity', 'unit']} | dict(scale=obj.scale)))
        for symbol, (value, unit, *_) in obj.params.items():
            if value is None:
                holes.append(dict(kind='parameter', box=key, symbol=symbol,
                                  signature=dict(quantity=obj.quantities.get(symbol, symbol), unit=unit, scale=obj.scale)))
        for function in obj.functions:
            if function.get('definition') is None:
                holes.append(dict(kind='function', box=key, symbol=function['name'], signature=function))

    def wire(morphism, key, src, dst, kind):
        sources = []
        for target_kind, mapping in [('state', morphism.alpha), ('env', morphism.alpha_env)]:
            for symbol, expression in mapping.items():
                dependencies = [dict(box=src, port=('state_' if str(x) in morphism.src.state else 'env_')+str(x))
                                for x in sorted(sp.sympify(expression).free_symbols, key=str)
                                if str(x) in morphism.src.state | morphism.src.env]
                sources.append(dict(sources=dependencies, target=dict(box=dst, port=('map_' if target_kind == 'state' else 'env_')+symbol),
                                    expression=expression, quantity=morphism.dst.quantities.get(symbol, symbol),
                                    unit=(morphism.dst.state | morphism.dst.env)[symbol]))
        discarded = [k for k in morphism.src.state if morphism.alpha.get(k) != sp.Symbol(k)] if morphism.provenance.get('compatible') is False else []
        wires.append(dict(id=key, name=morphism.name, kind=kind, source=src, target=dst,
                          alpha=morphism.alpha, alpha_env=morphism.alpha_env,
                          target_origin=morphism.provenance.get('target', 'unspecified'),
                          provenance=morphism.provenance, connections=sources, grounded=discarded))

    rows = [genome] + ([genome.functor['target']] if genome.functor else [])
    for row, g in enumerate(rows):
        keys = {id(obj): f'r{row}n{i}' for i, obj in enumerate(g.objects)}
        for i, obj in enumerate(g.objects):
            box(obj, keys[id(obj)], row, i, g.study,
                [m for m in g.morphisms if m.dst is obj], g.lineage)
        for i, morphism in enumerate(g.morphisms):
            wire(morphism, f'r{row}m{i}', keys[id(morphism.src)], keys[id(morphism.dst)],
                 'reduction' if 'reduction' in morphism.provenance else 'morphism')
        for i, morphism in enumerate(g.observables):
            key = f'r{row}o{i}'
            box(morphism.dst, key, row, None, g.study, [morphism], g.lineage)
            wire(morphism, f'r{row}b{i}', keys[id(morphism.src)], key, 'observable')
        for name, route in zip(g.route_names, g.routes):
            squares.append(dict(kind='route', row=row, theorem=name,
                                start=keys[id(g.objects[route['start']])], end=keys[id(g.objects[route['end']])],
                                chain=[f'r{row}m{i}' for i in range(route['start'], route['end'])],
                                path=[f'r{row}m{i}' for i in route['path']]))
        for i, entry in enumerate(g.lineage):
            if entry.get('edit') == 'add_term' and isinstance(entry['argument'],dict) and entry['argument'].get('cross_object'):
                at, state = entry['site']
                obj = g.objects[at]
                sources = [dict(box=keys[id(obj)], port='state_'+str(x))
                           for x in sorted(sp.sympify(entry['argument']['law']).free_symbols, key=str)
                           if str(x) in obj.state and str(x) != state]
                wires.append(dict(id=f'r{row}c{i}', kind='coupling', sources=sources,
                                  target=dict(box=keys[id(obj)], port='map_'+state),
                                  law=entry['argument']['law'], lineage_index=i))
        terminal = g.study.get('terminal', {})
        symbol = terminal.get('symbol', g.study.get('output'))
        if symbol and symbol not in g.objects[-1].state and not any(symbol in m.dst.state for m in g.observables):
            holes.append(dict(kind='terminal_map', box=keys[id(g.objects[-1])], symbol=symbol,
                              signature=terminal.get('signature', dict(quantity=symbol, unit='1', scale='observable'))))
    if genome.functor:
        f = genome.functor
        for i, morphism in f['components'].items():
            wire(morphism, f'eta_{i}', f'r0n{i}', f"r1n{f['objects'][i]}", 'component')
        for i, j in f['morphisms'].items():
            squares.append(dict(kind='naturality', theorem=f'nat_{i}',
                                edges=[f'r0m{i}', f'eta_{i+1}', f'r1m{j}', f'eta_{i}']))
    payload = dict(boxes=boxes, wires=wires, holes=holes, squares=squares, lineage=genome.lineage,
                   study=genome.study, classification=genome.classification, canonical=genome.canonical())
    return json.loads(json.dumps(payload, default=lambda value: asdict(value) if is_dataclass(value) else str(value)))
def _source(box):
    p = box['provenance']
    return '\n'.join(str(p[k]) for k in ('source', 'span', 'spans', 'assumption', 'assumptions', 'approximation', 'external_fill') if k in p) + '\n'.join(map(str, box['fills'])) or '\n'.join(dict.fromkeys(str(v[3]) for v in box['parameters'].values())) or 'source unspecified'
def to_dot(genome, view='categorical', log=None, verification=None, source_excerpt=None, unresolved=None):
    """Draw chains and proof boundaries or typed ports and open wiring."""
    data = to_json(genome) if genome is not None else dict(boxes=[], wires=[], squares=[], holes=[], lineage=[])
    boxes = {b['id']: b for b in data['boxes']}; q = lambda v: json.dumps(v, ensure_ascii=False)
    obligations = (verification or {}).get('obligations', [])
    common_params = {k:v for k,v in data['boxes'][0]['parameters'].items()
                     if all(b['parameters'].get(k) == v for b in data['boxes'])} if data['boxes'] else {}
    if len(common_params) < 4: common_params = {}
    stale = False
    if verification is not None:
        from formalgen.verification import claim_snapshot
        actual = hashlib.sha256(json.dumps(claim_snapshot(genome, {}, {})['genome'], sort_keys=True).encode()).hexdigest()
        stale = actual != verification.get('input_genome_hash')
    def proof_status(subject, kind=None):
        if stale: return 'stale evidence'
        rows = [r for r in obligations if r['subject'] == subject and (kind is None or r['kind'] == kind)]
        return next((state for state in ('failed', 'unsupported', 'blocked', 'not_checked')
                     if any(r['status'] == state for r in rows)), 'passed' if rows else 'not_checked')

    for w in data['wires']:
        for c in w.get('connections', []):
            target=boxes[c['target']['box']]; symbol=c['target']['port'].split('_',1)[1]
            quantities={boxes[s['box']]['quantities'].get(s['port'].split('_',1)[1]) for s in c['sources'] if (boxes[s['box']]['state']|boxes[s['box']]['env'])[s['port'].split('_',1)[1]]==c['unit'] and w['name'] in ('average','sum_weighted','stack')}-{None}
            if symbol not in target['quantities'] and len(quantities)==1: target['quantities'][symbol]=next(iter(quantities))
            c['quantity']=target['quantities'].get(symbol,c['quantity'])
    for b in boxes.values():
        b['members']=[m for m in b['members'] if set(m['states']) & set(b['state'])]
        for p in b['ports']: p['quantity']=b['quantities'].get(p['symbol'],p['quantity'])
    failure = (log or {}).get('failure_record') or {}; red, green, grey = '#b42318', '#18794e', '#667085'
    proofs = {r['square']: r for g in (log or {}).get('gates', []) if g['gate'] == 'lean' for r in g['evidence']['morphisms']}
    def status(name):
        if verification is not None: return proof_status(name)
        if failure.get('square') == name: return failure['gate']+' failed'
        return proofs[name].get('dynmorc', 'not run') if name in proofs else 'not run'
    def label(text):
        return '<BR ALIGN="LEFT"/>'.join(escape(line) for part in str(text).splitlines() for line in wrap(part, 80, break_long_words=False))
    def edge(src, dst, text, **attrs):
        dot.append(f'{src} -> {dst} ['+', '.join(f'{k}={q(str(v))}' for k,v in (dict(label=text, fontsize=10)|attrs).items())+'];')
    from formalgen.patterns import recognize
    caption = ' → '.join(str(e.get('operation', e.get('edit')))+' at '+str(e.get('site', e.get('source', e.get('parents', 'unspecified'))))+' ('+str((e['argument'] if isinstance(e.get('argument'),str) else recognize(data['lineage'][:i+1])) or 'unclassified')+')' for i,e in enumerate(data['lineage'])) or 'No recorded operations'
    if verification is not None:
        passed = sum(r['status'] == 'passed' for r in obligations)
        state = 'STALE EVIDENCE' if stale else verification['status'].upper()
        caption = f'MATHEMATICAL CHECK  {state}  |  {passed}/{len(obligations)} obligations passed'
        caption += '\nSource fidelity  '+verification.get('source_fidelity', 'not_assessed').replace('_', ' ')
        caption += '\nConstructed chain composition  '+proof_status('component', 'composition').replace('_', ' ')
        if verification.get('domain_inference_changed_claim'):
            caption += '\nProof uses the inferred domain bounds listed in the verification record'
        if source_excerpt:
            excerpt = source_excerpt[:600]+(' [excerpt truncated; complete source in evidence]' if len(source_excerpt)>600 else '')
            caption += '\n\n'+'\n'.join(line for part in excerpt.splitlines() for line in wrap(part, 115))
        if common_params:
            entries = [k+(' > 0' if len(v)>4 and v[4]=='positive' else '')+' ['+v[1]+']'+
                       (' in ['+', '.join(map(str,v[2]))+']' if v[2] is not None else ' = '+str(v[0]) if v[0] is not None else '') for k,v in common_params.items()]
            caption += '\n\n'+'\n'.join(wrap('Shared parameters  '+', '.join(entries), 115))
    layout = 'ranksep=0.8, splines=polyline, pad=0.25, fontname="Helvetica"' if verification is not None else 'ranksep=1.2, splines=line'
    dot = ['digraph Genome {', 'graph [rankdir=LR, bgcolor="white", nodesep=0.65, '+layout+', outputorder=edgesfirst];', 'node [shape=plain, fontname="Helvetica"]; edge [fontname="Helvetica"];', f'label={q(caption)}; labelloc='+('t; fontsize=13;' if verification is not None else 'b;')]

    for b in boxes.values():
        rows = [f'<TR><TD COLSPAN="2" BGCOLOR="#e9eef5"><B>{escape(b["name"])} {escape(", ".join(dict.fromkeys(b["quantities"].get(k,k).replace("_"," ") for k in b["state"])))} state, {escape(b["scale"])} scale</B></TD></TR>']
        if verification is not None:
            rows = [f'<TR><TD COLSPAN="2" BGCOLOR="#e9eef5"><B>{escape(b["name"])}</B> · {escape(b["scale"].replace("_", " "))}</TD></TR>']
        if view == 'wiring':
            for p in b['ports']:
                if p['kind'] != 'env' and any(p['symbol'] in m['states'] for m in b['members']): continue
                side = 'LEFT' if p['direction'] == 'input' else 'RIGHT'
                rows.append(f'<TR><TD COLSPAN="2" PORT="{escape(p["id"])}" ALIGN="{side}">{label(p["kind"]+" "+p["symbol"]+" · "+p["quantity"]+" ["+p["unit"]+"]")}</TD></TR>')
        elif verification is not None:
            rows += [f'<TR><TD COLSPAN="2" ALIGN="LEFT">{label(kind+" "+", ".join(s+" ["+u+"]" for s,u in b[k].items()))}</TD></TR>' for kind,k in [('State' if b['laws'] else 'Readout','state'),('Input','env')] if b[k]]
        else: rows += [f'<TR><TD COLSPAN="2" ALIGN="LEFT">{label(kind+" "+str(b[k]))}</TD></TR>' for kind,k in [('states','state'),('environment','env')]]
        rows += [f'<TR><TD COLSPAN="2" ALIGN="LEFT">{label("d"+k+"/dt = "+v)}</TD></TR>' for k,v in b['laws'].items()] or ['<TR><TD COLSPAN="2">terminal observable</TD></TR>']
        if verification is not None:
            for k, (lo, hi) in b['bounds'].items():
                rows.append(f'<TR><TD COLSPAN="2" ALIGN="LEFT">{label(str(lo)+" < "+k+" < "+str(hi))}</TD></TR>')
            for k, v in b['parameters'].items():
                if k in common_params: continue
                interval = '['+', '.join(map(str, v[2]))+']' if v[2] is not None else str(v[0]) if v[0] is not None else 'symbolic'
                sign = ' > 0,' if len(v)>4 and v[4]=='positive' else ''
                rows.append(f'<TR><TD COLSPAN="2" ALIGN="LEFT">{label(k+sign+" in "+interval+" ["+v[1]+"]")}</TD></TR>')
        else:
            rows.append(f'<TR><TD COLSPAN="2" ALIGN="LEFT"><FONT POINT-SIZE="9">{label(_source(b))}</FONT></TD></TR>')
        if b['members'] and (b['provenance'].get('family') or view=='wiring'):
            cells = [f'<TD><TABLE BORDER="1" CELLBORDER="0"><TR><TD><B>{escape(m["name"])} state</B></TD></TR>'+(''.join(f'<TR><TD PORT="{escape(p["id"])}" ALIGN="'+('LEFT' if p['direction']=='input' else 'RIGHT')+'">'+label(p['kind']+' '+p['symbol']+' · '+p['quantity']+' ['+p['unit']+']')+'</TD></TR>' for p in b['ports'] if p['symbol'] in m['states'] and p['kind']!='env') if view=='wiring' else '')+'<TR><TD>'+label('\n'.join('d'+k+'/dt = '+v for k,v in b['laws'].items() if k in m['states'])+'\n'+str(m['parameters']))+'</TD></TR></TABLE></TD>' for m in b['members']]
            rows.append('<TR><TD COLSPAN="2"><TABLE BORDER="0" CELLBORDER="1"><TR>'+('</TR><TR>' if view=='categorical' else '').join(cells)+'</TR></TABLE></TD></TR>')
            if b['provenance'].get('family'): rows.append(f'<TR><TD COLSPAN="2">family index {escape(str(b["provenance"]["family"]))}</TD></TR>')
        dot.append(f'{b["id"]} [group="row{b["row"]}", label=<<TABLE BORDER="1" CELLBORDER="0" CELLSPACING="0" CELLPADDING="5">'+''.join(rows)+'</TABLE>>];')
    for w in data['wires']:
        if w['kind'] == 'coupling':
            for s in w['sources']: edge(s['box']+(':'+s['port']+':e' if view=='wiring' else ''), w['target']['box']+(':'+w['target']['port']+':w' if view=='wiring' else ''), 'couples through '+w['law']+'\n'+s['port'][6:]+' ['+boxes[s['box']]['state'][s['port'][6:]]+']', color='#7c3aed', penwidth=2, constraint='false')
            continue
        name = w['name'] or boxes[w['source']]['name']+' → '+boxes[w['target']]['name']
        failed = failure and failure.get('square') in [name, boxes[w['source']]['name'], boxes[w['target']]['name']]+[r['theorem'] for r in data['squares'] if w['id'] in r.get('path', [])+r.get('edges', [])]
        failed = failed or failure and failure.get('gate') == 'behavior' and failure.get('square') in w['alpha'] and w['alpha'][failure['square']] != failure['square']
        color = red if failed else green if log and log['passed'] else grey
        text = name+' · '+('averages '+str(len(boxes[w['source']]['members']))+' members into' if name=='average' else 'maps '+', '.join(dict.fromkeys(boxes[w['source']]['quantities'].get(k,k) for k in boxes[w['source']]['state']))+' into '+', '.join(dict.fromkeys(boxes[w['target']]['quantities'].get(k,k) for k in w['alpha'])))+'\n'+ '\n'.join(k+' = '+v for k,v in w['alpha'].items())
        text += '\n'+ '\n'.join('α_E '+k+' = '+v for k,v in w['alpha_env'].items() if k != v)
        text += '\n'+w['target_origin']+' target · '+(failure['gate']+' failed' if failed else 'all gates passed' if log and log['passed'] else 'gates incomplete' if log else 'not run')
        if verification is not None:
            subject = 'map_'+w['id'].split('m')[-1] if w['kind'] not in ('observable', 'component') else name
            state = proof_status(subject)
            color = red if state == 'failed' else green if state == 'passed' else '#b54708'
            text = '\n'.join(k+' = '+v for k,v in w['alpha'].items())
            text += '\n'+'\n'.join(k+' = '+v for k,v in w['alpha_env'].items() if k != v)
            text += '\n'+('readout '+state.replace('_', ' ')+', no autonomous dynamics' if w['kind'] == 'observable' else 'map '+state.replace('_', ' '))
        for square in data['squares']:
            if w['id'] in square.get('path', []) or w['id'] == square.get('edges', [None])[0]: text += '\n'+square['theorem']+' · '+status(square['theorem'])
        reduction = 'compatible' in w['provenance']
        if reduction: text += '\nβ compatible '+str(w['provenance']['compatible'])+' · witness '+str(w['provenance'].get('witness', 'none'))+'\n'+status(name)
        attrs = dict(color=color, fontcolor=color, style='dashed' if w['kind']=='component' else 'solid', constraint='false' if w['kind'] in ('component','observable','reduction') else 'true')
        if reduction: attrs['color'] = color+':'+color
        if view == 'categorical': edge(w['source'], w['target'], text, **attrs)
        else:
            for i,c in enumerate(w['connections']):
                for j,s in enumerate(c['sources']): edge(s['box']+':'+s['port']+':e', c['target']['box']+':'+c['target']['port']+':w', (text+'\n' if i==j==0 else '')+c['quantity']+' ['+c['unit']+'] = '+c['expression'], **attrs)
        for state in w['grounded']:
            key = w['id']+'_ground_'+state; dot.append(f'{key} [label={q("⏚ discarded "+state)}, shape=plaintext];')
            edge(w['source']+(':'+ 'state_'+state+':e' if view=='wiring' else ''), key, state+' ['+boxes[w['source']]['state'][state]+']', color=grey, constraint='false')
        if w['kind'] in ('observable','reduction'): dot.append('{rank=same; '+w['source']+'; '+w['target']+';}')
        if view=='categorical' and reduction and w['provenance']['compatible']:
            a,b=w['id']+'_f',w['id']+'_g'; dot.extend([f'{a} [shape=box, label="source tangent rates"];',f'{b} [shape=box, label="reduced tangent rates"];', '{rank=same; '+a+'; '+b+';}'])
            edge(w['source'],a,'evolves by f',color=grey); edge(w['target'],b,'evolves by g',color=grey)
            edge(a,b,'pushes forward by Dβ\n'+name+' · '+status(name),color=color+':'+color,constraint='false')
    if view == 'categorical':
        columns={}
        for b in boxes.values():
            if b['index'] is not None and not b['provenance'].get('reduced'): columns.setdefault((b['scale'],sum(a['row']==b['row'] and a['scale']==b['scale'] and a['index'] is not None and a['index']<b['index'] for a in boxes.values())),[]).append(b['id'])
        for aligned in columns.values(): dot.append('{rank=same; '+'; '.join(aligned)+';}')
    else:
        for i,h in enumerate(data['holes']):
            key = 'hole_'+str(i); dot.append(f'{key} [shape=plaintext, label={q("◇ hole "+h["kind"]+" "+str(h["signature"]))}];')
            edge(key, h['box']+(':'+h['port']+':w' if 'port' in h else ''), 'requires '+str(h['signature']), style='dashed', color='#b54708')
    if verification is not None:
        gaps = unresolved if unresolved is not None else next((r.get('unresolved', []) for r in obligations if r['kind']=='supported_scope'), [])
        notes = [r['subject']+'  '+r['reason'] for r in gaps]
        notes += [r.get('kind', 'unclassified')+'  '+r['subject']+'  '+r['reason']
                  for r in verification.get('source_gaps', [])+verification.get('numerical_conditions', []) if r not in gaps]
        if notes:
            dot.append('unresolved [label='+q('SOURCE GAPS AND CONDITIONS\n'+'\n'.join(line for text in notes for line in wrap(text, 75)))+', shape=box, style="rounded,dashed", color="#b54708", fontcolor="#92400e"];')
            if data['boxes']: dot.append(data['boxes'][-1]['id']+' -> unresolved [style=invis];')
        if not data['boxes']:
            dot.append('empty [shape=box, label="No supported composition was constructed", color="#b54708"];')
    return '\n'.join(dot+['}'])
def render(genome, path=None, view='categorical', log=None, verification=None, source_excerpt=None, unresolved=None):
    """Render the diagram with Graphviz in the format selected by the output suffix."""
    format = Path(path).suffix[1:] if path else 'svg'
    content = subprocess.run(['dot', '-T'+format], input=to_dot(genome, view, log, verification, source_excerpt, unresolved).encode(), capture_output=True, check=True).stdout
    if path is None: return content.decode()
    Path(path).parent.mkdir(parents=True, exist_ok=True); Path(path).write_bytes(content)
    return Path(path)
def to_html(genome, log=None):
    """Write an HTML view of the diagram, equations, source references, and check results."""
    data = to_json(genome); rows = []
    for b in data['boxes']:
        for state,unit in b['state'].items():
            law = r'\('+('\\frac{d '+sp.latex(sp.Symbol(state))+'}{dt}' if state in b['laws'] else sp.latex(sp.Symbol(state)))+r'\,'+('= '+sp.latex(sp.sympify(b['laws'][state], locals={k:sp.Symbol(k) for k in b['state'] | b['env'] | b['parameters']})) if state in b['laws'] else r'\text{terminal observable}')+r'\)'
            rows.append('<tr>'+''.join('<td>'+escape(str(v))+'</td>' for v in [b['name'], state, law, unit+('/s' if state in b['laws'] else ''), _source(b)])+'</tr>')
    gates = ''.join('<tr>'+''.join('<td>'+escape(str(v))+'</td>' for v in [r['gate'], r['passed'], json.dumps(r['evidence'])])+'</tr>' for r in (log or {}).get('gates', []))
    svg = render(genome, log=log); svg = svg[svg.index('<svg'):]
    return '<!doctype html><html><head><meta charset="utf-8"><title>Genome diagram</title><style>body{font:14px system-ui;margin:24px;color:#17202a}.layout{display:grid;grid-template-columns:1fr 1fr;gap:20px}.diagram{overflow:auto;max-height:85vh}table{border-collapse:collapse}td,th{padding:8px;border:1px solid #ccd3dc;vertical-align:top}td{white-space:pre-wrap;overflow-wrap:anywhere}svg{max-width:none}caption{text-align:left;font-weight:bold}details{margin-top:20px}</style><script async src="https://cdnjs.cloudflare.com/ajax/libs/mathjax/3.2.2/es5/tex-mml-chtml.js"></script></head><body><h1>Categorical genome</h1><div class="layout"><div class="diagram">'+svg+'</div><table><caption>Evolution laws and sources</caption><tr><th>Object</th><th>State</th><th>Rate law</th><th>Units</th><th>Source</th></tr>'+''.join(rows)+'</table></div><p>Lineage '+escape(json.dumps(data['lineage'],ensure_ascii=False))+'</p><details open><summary>Gate evidence</summary><table><tr><th>Gate</th><th>Passed</th><th>Evidence</th></tr>'+gates+'</table></details></body></html>'
def write(genome, folder, log):
    render(genome, folder/'diagram.svg', log=log)
    (folder/'diagram.html').write_text(to_html(genome, log))



INK, GREY = '#171717', '#929090'


def pretty(unit):
    return re.sub(r'\*\*(\d)', lambda m: '⁰¹²³⁴⁵⁶⁷⁸⁹'[int(m[1])], unit).replace('*', '·')


def static(candidate, reference, verification, audit, path, title=''):
    """Draw a static composition, number its equations, and show its verification status."""
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    from matplotlib.font_manager import FontProperties
    from matplotlib.patches import FancyBboxPatch
    from matplotlib.textpath import TextPath

    encoded = lambda value: json.dumps(value, sort_keys=True, ensure_ascii=False, default=str)
    hashes = {name + '_sha256': hashlib.sha256(encoded(value).encode()).hexdigest()
              for name, value in [('candidate', candidate), ('reference', reference),
                                  ('verification', verification), ('audit', audit)]}
    objects = {row['name']: row for row in candidate.get('objects', [])}
    maps = {row['name']: row for row in candidate.get('maps', [])}
    path_names = candidate.get('path', verification.get('reference', {}).get('path', []))
    path_maps = [maps[name] for name in path_names if name in maps]
    chain = []
    if path_maps:
        chain = [path_maps[0]['src']]
        for row in path_maps:
            if row['src'] != chain[-1]:
                chain = []
                break
            chain.append(row['dst'])
    composable = (bool(path_maps) and len(path_maps) == len(path_names)
                  and len(chain) == len(path_maps) + 1 and all(name in objects for name in chain))
    if not composable:
        chain = list(objects)
    display_maps = path_maps if composable else list(maps.values())

    relation_ids = [row['id'] for row in reference.get('relations', [])]
    evidence_ids = list(reference.get('evidence', {}))
    scale_ids = [row['id'] for row in reference.get('scales', [])]
    condition_ids = [row['id'] for row in reference.get('conditions', [])]
    def complete(rows, ids, verdict):
        return (sorted(row.get('id') for row in rows) == sorted(ids)
                and len(rows) == len(ids) and all(row.get(verdict) is True for row in rows))
    audit_bound = (bool(relation_ids and evidence_ids and scale_ids)
        and complete(audit.get('relation_checks', []), relation_ids, 'supported')
        and complete(audit.get('evidence_checks', []), evidence_ids, 'supported')
        and complete(audit.get('scale_checks', []), scale_ids, 'covered')
        and complete(audit.get('condition_checks', []), condition_ids, 'justified'))
    provenance_bound = all(
        (row.get('observed_basis'), row.get('observed_source_id')) ==
        (reference['evidence'][row['id']].get('basis'), reference['evidence'][row['id']].get('source_id'))
        for row in audit.get('evidence_checks', []) if row.get('id') in reference.get('evidence', {}))
    audit_declared_bound = all(audit.get(name + '_sha256') == hashes[name + '_sha256']
                               for name in ('candidate', 'reference'))
    source_audit = (audit_bound and provenance_bound and audit_declared_bound
        and all(audit.get(key) is True for key in ('accepted', 'complete', 'categorical_valid'))
        and audit.get('representation', 'static_maps') == 'static_maps'
        and not audit.get('local_evidence_errors')
        and not any(row.get('blocking') for row in reference.get('gaps', [])))
    obligations = verification.get('obligations', [])
    lean = verification.get('receipts', {}).get('lean', {})
    candidate_bound = (verification.get('candidate') == candidate
                       or verification.get('candidate_sha256') == hashes['candidate_sha256'])
    mathematics = (verification.get('status') == 'passed' and bool(obligations)
                   and all(row.get('status') == 'passed' for row in obligations)
                   and lean.get('returncode') == 0 and candidate_bound)
    physical = candidate.get('physical_diagram', {})
    components = physical.get('components', [])
    connections = physical.get('connections', [])
    component_ids = {row['id'] for row in components}
    physical_scales = {item for row in components for item in row.get('scale_ids', [])}
    physical_relations = {item for row in components for item in row.get('relation_ids', [])}
    physical_relations |= {item for row in connections for item in row.get('relation_ids', [])}
    diagram_bound = (bool(components) and set(scale_ids) <= physical_scales
                     and set(relation_ids) <= physical_relations
                     and all(row.get('source') in component_ids and row.get('target') in component_ids
                             for row in connections))
    known = set(objects) | set(maps)
    coverage = candidate.get('coverage', {})
    coverage_bound = (set(coverage) == set(relation_ids)
                      and all(value and set(value) <= known for value in coverage.values()))
    no_required_gap = not any(row.get('kind') == 'required_relation'
                              for row in candidate.get('gaps', []) + verification.get('reference', {}).get('gaps', []))
    audit_failure = bool(audit) and any(audit.get(key) is False
                                      for key in ('accepted', 'complete', 'categorical_valid'))
    explicit_failure = verification.get('status') == 'failed' or audit_failure

    params = candidate.get('params', {})
    from formalgen.lean_static import function_registry
    functions = function_registry(candidate.get('objects', []))
    function_key = [dict(name=name, args=row['args'], unit=row['unit'], type=row['type'],
                         argument_units=row['argument_units'], argument_types=row['argument_types'],
                         declared_on=row['declared_on'])
                    for name, row in functions.items()]
    function_names = {row['name'] for row in function_key}
    controls = [f"{name} [{row.get('unit', '?')}]" for name, row in params.items()]
    terminal = objects.get(chain[-1], {}) if composable else {}
    mathematical_reference = verification.get('reference', {})
    outputs = mathematical_reference.get('outputs', {})
    if not isinstance(outputs, dict):
        outputs = {}
    readouts = list(outputs) or list(terminal.get('fields', {}))
    if not readouts and isinstance(reference.get('outputs'), list):
        readouts = [row['name'] for row in reference['outputs']]

    from itertools import combinations_with_replacement, product
    from matplotlib.mathtext import MathTextParser

    def wrap_mm(value, limit, size=5.7):
        measure = lambda line: TextPath((0, 0), line,
            prop=FontProperties(family='Arial', size=size)).get_extents().width * 25.4 / 72
        lines, line = [], ''
        for word in str(value).split():
            trial = word if not line else line + ' ' + word
            if line and measure(trial) > limit:
                lines.append(line)
                line = word
            else:
                line = trial
        return lines + ([line] if line else [])
    suffix = re.compile(r'^(.*?)(\d+)$')
    letters = 'ijklmnop'
    def static_sym(name):
        head, *subscripts = str(name).split('_')
        match = re.match(r'^([A-Za-z]+)(\d*)$', head)
        if match:
            word, digits = match.groups()
            word = {'eps': 'varepsilon', 'epsilon': 'varepsilon', 'lambda': 'lamda'}.get(word, word)
            base = sp.latex(sp.Symbol(word)).replace(r'\bar{', r'\overline{')
            subscripts = ([digits] if digits else []) + subscripts
        else:
            base = sp.latex(sp.Symbol(head))
        return base + (r'_{' + ','.join(subscripts) + '}' if subscripts else '')

    def static_tex(lhs, rhs):
        try:
            expression = re.sub(r'\blambda\b', 'lamda', str(rhs).split('=')[-1].replace('^', '**'))
            names = set(re.findall(r'[A-Za-z_]\w*', expression)) - {
                'sin', 'cos', 'exp', 'tan', 'asin', 'acos', 'atan', 'abs', 'Abs', 'log', 'sqrt', 'pi'}
            parsed = sp.sympify(expression, locals={
                name: sp.Function(name) if name in function_names else sp.Symbol(name)
                for name in names
            })
            body = static_body(parsed)
            value = '$' + static_sym(lhs) + ' = ' + body.replace(r'\left', '').replace(r'\right', '') + '$'
            MathTextParser('path').parse(value)
            return value
        except Exception:
            return str(lhs) + ' = ' + str(rhs).replace('**', '^').replace('*', '·')

    def static_body(expression):
        return sp.latex(expression, symbol_names={symbol: static_sym(symbol.name)
                                                   for symbol in expression.free_symbols}).replace(
                                                       r'\left', '').replace(r'\right', '')

    def index_note(indices, latex=False):
        lengths = {len(index) for index in indices}
        if len(lengths) != 1 or next(iter(lengths)) > len(letters):
            values = ','.join(indices)
            return (r'\iota\in\{' + values + r'\}' if latex else f'ι∈{{{values}}}')
        count = next(iter(lengths))
        names = list(letters[:count])
        values = [sorted({index[position] for index in indices}) for position in range(count)]
        full = {''.join(entry) for entry in product(*values)} == set(indices)
        if full:
            if len({tuple(value) for value in values}) == 1:
                names_text = ','.join(names)
                values_text = ','.join(values[0])
                return (names_text + r'\in\{' + values_text + r'\}' if latex
                        else f'{names_text}∈{{{values_text}}}')
            pieces = []
            for name, value in zip(names, values):
                rhs = value[0] if len(value) == 1 else '{' + ','.join(value) + '}'
                pieces.append((name + '=' + rhs) if len(value) == 1 else
                              (name + r'\in\{' + ','.join(value) + r'\}' if latex else f'{name}∈{rhs}'))
            return (r',\ '.join(pieces) if latex else ', '.join(pieces))
        tuples = ','.join('(' + ','.join(index) + ')' for index in indices)
        names_text = ','.join(names)
        return (r'(' + names_text + r')\in\{' + tuples + r'\}' if latex
                else f'({names_text})∈{{{tuples}}}')

    def indexed_symbol(base, count):
        return base.rstrip('_') + '_' + letters[:count]

    def normalized_assignment(lhs, rhs):
        match = suffix.match(lhs)
        if not match:
            return lhs, str(rhs), None
        base, digits = match.groups()
        normalized_lhs = indexed_symbol(base, len(digits))
        def replace_token(token_match):
            token = token_match.group()
            token_suffix = suffix.match(token)
            if not token_suffix or not token_suffix.group(2).startswith(digits):
                return token
            token_base, token_digits = token_suffix.groups()
            return indexed_symbol(token_base, len(digits)) + token_digits[len(digits):]
        normalized_rhs = re.sub(r'\b[A-Za-z_]\w*\b', replace_token, str(rhs))
        return normalized_lhs, normalized_rhs, digits

    def equation_families(row):
        groups = {}
        for lhs, rhs in row.get('assignments', {}).items():
            normalized_lhs, normalized_rhs, digits = normalized_assignment(lhs, rhs)
            key_ = (normalized_lhs, normalized_rhs) if digits is not None else (lhs, str(rhs))
            groups.setdefault(key_, []).append(dict(lhs=lhs, rhs=str(rhs), index=digits))
        families = []
        for (normalized_lhs, normalized_rhs), members in groups.items():
            indices = [member['index'] for member in members if member['index'] is not None]
            grouped = len(members) > 1 and len(indices) == len(members)
            display_lhs = normalized_lhs if grouped else members[0]['lhs']
            display_rhs = normalized_rhs if grouped else members[0]['rhs']
            definitions = []
            equation = None
            if len(str(display_rhs)) > 100:
                try:
                    normalized = sp.together(sp.sympify(display_rhs))
                    numerator, denominator = sp.fraction(normalized)
                    if denominator != 1:
                        numerator, denominator = sp.factor_terms(numerator), sp.factor_terms(denominator)
                        subscript = display_lhs.split('_', 1)[1] if '_' in display_lhs else 'aux'
                        denominator_name = 'D_' + subscript
                        denominator_tex = static_sym(denominator_name)
                        terms = denominator.as_ordered_terms()
                        if len(terms) > 1:
                            aliases = []
                            for number, term in enumerate(terms, 1):
                                alias = denominator_tex + f'^{{({number})}}'
                                aliases.append(alias)
                                definitions.append(f'${alias} = {static_body(term)}$')
                            definitions.append('$' + denominator_tex + ' = ' + ' + '.join(aliases) + '$')
                        else:
                            definitions.append(f'${denominator_tex} = {static_body(denominator)}$')
                        equation = ('$' + static_sym(display_lhs) + r' = \frac{' +
                                    static_body(numerator) + '}{' + denominator_tex + '}$')
                except Exception:
                    pass
            if equation is None:
                equation = static_tex(display_lhs, display_rhs)
            if grouped:
                note = index_note(indices, latex=True)
                equation = equation[:-1] + r',\quad ' + note + '$' if equation.startswith('$') else equation + '; ' + index_note(indices)
            families.append(dict(equation=equation, display_equations=definitions + [equation],
                                 display_only_definitions=definitions, members=members))
        return families

    def coordinate_groups(fields):
        groups = {}
        for name, unit in fields.items():
            match = suffix.match(name)
            key_ = (match.group(1), unit) if match else (name, unit)
            groups.setdefault(key_, []).append(dict(symbol=name, unit=unit,
                                                    index=match.group(2) if match else None))
        records = []
        for (base, unit), members in groups.items():
            indices = [member['index'] for member in members if member['index'] is not None]
            if len(members) > 1 and len(indices) == len(members):
                symbol = indexed_symbol(base, len(indices[0]))
                note = index_note(indices, latex=True)
                display = '$' + static_sym(symbol) + r',\ ' + note + '$'
                plain = symbol + ', ' + index_note(indices)
            else:
                display = '$' + static_sym(members[0]['symbol']) + '$'
                plain = members[0]['symbol']
            records.append(dict(display=f'{display} [{pretty(unit)}]', plain=f'{plain} [{pretty(unit)}]',
                                members=members))
        return records

    def pack_groups(groups, limit=42):
        lines, displays, length = [], [], 0
        for group in groups:
            extra = len(group['plain']) + (3 if displays else 0)
            if displays and length + extra > limit:
                lines.append('   '.join(displays)); displays, length = [], 0
            displays.append(group['display']); length += extra
        if displays:
            lines.append('   '.join(displays))
        return lines

    equations = {row['name']: equation_families(row) for row in display_maps}
    coordinate_key = []
    for name in chain + [name for name in objects if name not in chain]:
        if name not in objects:
            continue
        row = objects[name]
        groups = coordinate_groups(row.get('fields', {}))
        coordinate_key.append(dict(name=name, scale=row.get('scale', ''), groups=groups,
                                   lines=pack_groups(groups), bounds=row.get('bounds', {}),
                                   conditions=row.get('conditions', [])))
    parameter_groups = coordinate_groups({name: row.get('unit', '?') for name, row in params.items()})
    if parameter_groups:
        coordinate_key.append(dict(name='Parameters', scale='declared constants', groups=parameter_groups,
                                   lines=pack_groups(parameter_groups)))

    rc = {'font.family': 'Arial', 'font.size': 6.5, 'mathtext.fontset': 'custom',
          'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
          'mathtext.fallback': 'stix',
          'svg.fonttype': 'none', 'pdf.fonttype': 42}
    from formalgen import plotting as kit
    plt.rcParams.update(rc)
    parser = MathTextParser('path')
    width = lambda value, size=6.5: parser.parse(value, dpi=72, prop=FontProperties(family='Arial', size=size)).width * 25.4 / 72
    gold_dark, gold_light = '#B7860B', '#FDEFC3'
    reference_equality = (mathematics and composable
        and mathematical_reference.get('src') == chain[0]
        and mathematical_reference.get('dst') == chain[-1]
        and mathematical_reference.get('path') == path_names
        and set(outputs) == set(terminal.get('fields', {}))
        and ((verification.get('engine') == 'Lean 4 plus mathlib only'
              and verification.get('certificate',{}).get('passed')
              and 'LeanStaticComposition.candidate_equals_reference' in verification['certificate'].get('axioms',{}))
             or any(row.get('subject') == 'reference_equality'
                and row.get('kind') in ('symbolic_equality', 'domain_equality')
                and row.get('status') == 'passed' for row in obligations)))
    accepted = (mathematics and source_audit and diagram_bound and coverage_bound
                and no_required_gap and composable and reference_equality)
    state = 'ACCEPTED' if accepted else 'FAILED' if explicit_failure else 'INCOMPLETE'
    carry = {row['name']: [lhs for lhs, rhs in row.get('assignments', {}).items()
                          if lhs == str(rhs).strip()] for row in display_maps}
    numbered, map_numbers = [], {}
    for row in display_maps:
        map_numbers[row['name']] = []
        for family in equations[row['name']]:
            if all(member['lhs'] == member['rhs'].strip() for member in family['members']):
                continue
            numbered.append(dict(number=len(numbered) + 1, map=row['name'], **family))
            map_numbers[row['name']].append(len(numbered))

    # Retain supported scales before optimizing their match to object and map names.
    scales = reference.get('scales') or [dict(id='composition', name='composition')]
    aliases = [{row['id'].lower(), row['id'].lower().split('_', 1)[-1], row['name'].lower()} for row in scales]
    tags = {row['id']: row.get('scale_ids', []) for row in reference.get('relations', [])}
    names = [set((row['name'] + '_' + re.sub(r'(?<=[a-z])(?=[A-Z])', '_', row['dst'])).lower().split('_'))
             for row in display_maps]
    score = [[sum(scale['id'] in tags.get(relation, []) for relation, where in coverage.items() if row['name'] in where)
              + 10 * (str(objects.get(row['dst'], {}).get('scale', '')).lower() in aliases[k] or bool(aliases[k] & names[i]))
              for k, scale in enumerate(scales)] for i, row in enumerate(display_maps)]
    best = max(combinations_with_replacement(range(len(scales)), len(display_maps)),
               key=lambda seq: (len({k for i, k in enumerate(seq) if score[i][k] > 0}),
                                sum(score[i][k] for i, k in enumerate(seq)), [-k for k in seq]))
    groups = []
    for row, k in zip(display_maps, best):
        if groups and groups[-1]['scale'] == k:
            groups[-1]['maps'].append(row)
        else:
            groups.append(dict(scale=k, maps=[row]))

    for group in groups:
        group['name'] = re.sub(r'^[sS]_', '', scales[group['scale']]['id']).replace('_', ' ')
        group['laws'] = [number for row in group['maps'] for number in map_numbers[row['name']]]
    checked = obligations
    passed = sum(row.get('status') == 'passed' for row in checked)

    heading = title or 'Static multiscale composition'
    audit_status = 'passed' if source_audit else 'failed' if audit_failure else 'unbound or incomplete' if audit else 'not run'
    audit_label = 'Source audit ' + audit_status
    if audit.get('stage') == 'reference':
        reference_status = ('accepted' if all(audit.get(key) is True for key in
                            ('accepted', 'complete', 'categorical_valid')) else 'failed' if audit_failure else 'incomplete')
        audit_label = f'Reference audit {reference_status}; composition audit not run'
        audit_status = 'not run'

    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    appendix_path = path.with_name(path.stem + '_laws.pdf').resolve()
    key = hashes | dict(status=state.lower(), accepted=accepted, mathematics_passed=mathematics,
        source_audit_passed=source_audit,
        source_audit_status=audit_status,
        source_audit_bound=audit_bound and provenance_bound and audit_declared_bound,
        evidence_provenance_bound=provenance_bound,
        candidate_verification_bound=candidate_bound, physical_diagram_bound=diagram_bound,
        physical_coverage_bound=coverage_bound, obligations=obligations,
        physical_diagram=physical, objects=candidate.get('objects', []), maps=candidate.get('maps', []),
        path=path_names, coverage=coverage, shared_parameters=controls,
        parameter_key=params, function_key=function_key, conditions=candidate.get('conditions', []),
        external_controls=[f'{name} [{pretty(unit)}]' for name, unit in objects.get(chain[0], {}).get('fields', {}).items()] if composable else [],
        readouts=readouts, terminal_fields=terminal.get('fields', {}),
        equation_families=equations, coordinate_key=coordinate_key,
        numbered_equations=numbered, carry_assignments=carry,
        carry_rule='Each named carried target coordinate equals the source coordinate of the same name.',
        composition=dict(maps=path_names, objects=chain if composable else [], composable=composable,
                         reference_equality=reference_equality,
                         mathematical_reference=mathematical_reference,
                         equation='F = ' + ' ∘ '.join(f'f_{i}' for i in range(len(path_maps), 0, -1)) if composable else None),
        appendix_pdf=str(appendix_path) if appendix_path else None,
        mathematical_checks=dict(passed=passed, total=len(checked)),
        layout=dict(scale_groups=[dict(scale=scales[group['scale']]['id'], name=group['name'], laws=group['laws'],
                                       maps=[row['name'] for row in group['maps']]) for group in groups]),
        visual_language=dict(convention='coordinate string diagram with boxes named by the quantity they compute',
            tensor='stacked boxes have disjoint coordinate inputs and retain joint domain constraints', status='check passed, cross failed, dashed circle open',
            commuting_square='composite proved equal to the independent reference'),
        semantics=('physical multiscale relations and typed static maps composed by substitution; no dynamics claimed'
                   if composable else 'unjoined local static maps; no composite or reference equality claimed'))
    # The numbered-equation sheet accompanies the PNG diagram and the PDF diagram.
    if path.suffix.lower() in ('.pdf', '.png'):
        from matplotlib.backends.backend_pdf import PdfPages
        from textwrap import wrap

        pages, page, page_y, section = [], [], 24, ''
        def appendix_row(value, height=4.3, size=7, kind='text', number=None, keep=0):
            nonlocal page, page_y
            if page_y + height + keep > 278:
                pages.append(page)
                page = ([] if kind == 'heading' else
                        [dict(value=section + ' (continued)', y=24, size=8, kind='heading', number=None)])
                page_y = 24 if kind == 'heading' else 31
            page.append(dict(value=value, y=page_y + height / 2, size=size, kind=kind, number=number))
            page_y += height

        def appendix_text(value, mono=False, size=7):
            lines = wrap(str(value), width=112, break_long_words=True, break_on_hyphens=False) if mono else wrap_mm(value, 184, size)
            for value in lines:
                appendix_row(value, kind='literal' if mono else 'text', size=size)

        def appendix_heading(value):
            nonlocal section
            section = value
            appendix_row(value, height=9, size=8, kind='heading', keep=8)

        appendix_text('Complete local laws in composition order. Carry assigns each named target coordinate its source value.')
        if not composable:
            appendix_text('The candidate declares no composable path. These local maps do not establish a composite or a reference equality.')
        scale_of = {row['name']: group['name'] for group in groups for row in group['maps']}
        for row in display_maps:
            appendix_heading(scale_of[row['name']] + '   ' + row['name'].replace('_', ' '))
            for family in (item for item in numbered if item['map'] == row['name']):
                for offset, equation in enumerate(family['display_equations']):
                    parsed = parser.parse(equation, dpi=72, prop=FontProperties(family='Arial', size=8))
                    size = min(8, 8 * 170 / max(parsed.width * 25.4 / 72, 1))
                    height = max(5, parsed.height * 25.4 / 72 * size / 8 + 2.5)
                    appendix_row(equation, height=height, size=size, kind='equation',
                        number=family['number'] if offset == len(family['display_equations']) - 1 else None)
            if carry[row['name']]:
                appendix_text('Carry target = source for ' + ', '.join(carry[row['name']]) + '.', mono=True)
            for condition in row.get('conditions', []):
                appendix_text('Map condition  ' + str(condition), mono=True)

        pages.append(page); page, page_y = [], 24
        appendix_text('Object coordinates retain their literal field names and declared units. Bounds and additional domain conditions are reproduced below.')
        for cell in coordinate_key:
            if cell['name'] == 'Parameters':
                continue
            row = objects[cell['name']]
            appendix_heading(row['name'].replace('_', ' '))
            if row.get('scale'):
                appendix_text(row['scale'], size=7)
            for name, unit in row.get('fields', {}).items():
                bounds = row.get('bounds', {}).get(name)
                appendix_text(f'{name} [{unit}]' + ('   bounds ' + json.dumps(bounds, ensure_ascii=False) if bounds is not None else ''), mono=True)
            if row.get('conditions'):
                appendix_row('Additional domain conditions', height=6, size=7, kind='label', keep=5)
                for condition in row['conditions']:
                    appendix_text(condition, mono=True)
        if params:
            appendix_heading('Shared parameters')
            for name, row in params.items():
                appendix_text(f'{name} [{row.get("unit", "?")}]   ' + json.dumps(
                    {key_: value for key_, value in row.items() if key_ != 'unit'}, ensure_ascii=False), mono=True)
        if function_key:
            appendix_heading('Frozen source functions')
            for row in function_key:
                appendix_text(
                    f"{row['name']}({', '.join(row['args'])}) [{row.get('unit', '?')}]   "
                    f"declared on {', '.join(row['declared_on'])}",
                    mono=True,
                )
        if candidate.get('conditions'):
            appendix_heading('Shared domain conditions')
            for condition in candidate['conditions']:
                appendix_text(condition, mono=True)
        pages.append(page)
        key['appendix_pages'] = [dict(page=index, equation_numbers=[item['number'] for item in rows if item['number'] is not None],
                                     headings=[item['value'] for item in rows if item['kind'] == 'heading'])
                                 for index, rows in enumerate(pages, 1)]
        with PdfPages(appendix_path, metadata={'Title': heading + ' · complete laws and domains'}) as pdf:
            for index, rows in enumerate(pages, 1):
                appendix = plt.figure(figsize=(210 / 25.4, 297 / 25.4), facecolor='white')
                page_ax = appendix.add_axes([0, 0, 1, 1])
                page_ax.set(xlim=(0, 210), ylim=(297, 0)); page_ax.axis('off')
                page_ax.text(12, 9, heading + ' · laws and domains', fontsize=9, weight='bold', va='center')
                page_ax.text(12, 15, f'{state}   {audit_label}', fontsize=6.5, va='center')
                page_ax.plot([12, 198], [19, 19], color=INK, lw=.55)
                for item in rows:
                    x = 23 if item['kind'] == 'equation' else 12
                    if item['kind'] == 'heading':
                        page_ax.add_patch(FancyBboxPatch((11, item['y'] - 3), 188, 6,
                            boxstyle='round,pad=0,rounding_size=.5', fc=gold_light, ec=gold_dark, lw=.45))
                    page_ax.text(x, item['y'], item['value'], fontsize=item['size'], va='center',
                        weight='bold' if item['kind'] in ('heading', 'label') else 'normal',
                        fontfamily='DejaVu Sans Mono' if item['kind'] == 'literal' else 'Arial',
                        parse_math=item['kind'] != 'literal')
                    if item['number'] is not None:
                        page_ax.text(12, item['y'], f'({item["number"]})', fontsize=7, va='center')
                page_ax.plot([12, 198], [283, 283], color=GREY, lw=.45)
                page_ax.text(12, 289, f'Candidate SHA256 {hashes["candidate_sha256"]}', fontsize=5.5, va='center')
                page_ax.text(198, 289, f'{index} / {len(pages)}', fontsize=6, ha='right', va='center')
                pdf.savefig(appendix, facecolor='white'); plt.close(appendix)
    path.with_name(path.stem + '_key.json').write_text(json.dumps(key, indent=2, ensure_ascii=False, default=str) + '\n')
    mark = 'ok' if accepted else 'failed' if state == 'FAILED' else 'open'
    if composable:
        figure([(heading, '', candidate, ((), ()))], path, status=mark, commuting=reference_equality)
    else:
        fig, ax = kit.page(183, 20)
        kit.text(ax, 4, 6, heading, 7.5, ha='left', weight='bold')
        kit.check(ax, 8 + 1.6*len(heading), 6, 1.6, mark)
        kit.text(ax, 4, 13, f'No composable path. The equation sheet lists {len(display_maps)} local maps.', 7, ha='left')
        fig.savefig(path, dpi=400, facecolor='white')
        plt.close(fig)
    return path


GREEN, YELLOW = '#0F7216', '#F4BD18'
tint = lambda colour, t: mc.to_hex(1 - t*(1 - np.array(mc.to_rgb(colour))))
GREEK = {'eps': r'\varepsilon', 'theta': r'\theta', 'delta': r'\delta', 'sigma': r'\sigma', 'psi': r'\psi', 'eta': r'\eta',
         'gamma': r'\gamma', 'phi': r'\phi', 'kappa': r'\kappa', 'nu': r'\nu', 'rho': r'\rho', 'beta': r'\beta',
         'alpha': r'\alpha', 'Delta': r'\Delta', 'tau': r'\tau', 'omega': r'\omega', 'mu': r'\mu', 'xi': r'\xi', 'chi': r'\chi'}


def symbol(field):
    head, *rest = field.split('_')
    return f"${GREEK.get(head, head)}" + (f"_{{{','.join(rest)}}}$" if rest else '$')


def chain(row):
    """Return the declared path or infer the chain through consecutive objects."""
    order = [o['name'] for o in row['objects']]
    lookup = {m['name']: m for m in row['maps']}
    return ([lookup[n] for n in row['path']] if 'path' in row else
            [m for m in row['maps'] if order.index(m['dst']) == order.index(m['src']) + 1]
            or [m for m in row['maps'] if m['src'] == m['dst']])


def circuit(row):
    """Boxes, wires and condition outputs of one composition, read from its map assignments.

    Static objects carry fields and maps carry assignments; dynamic objects carry states and maps carry alpha.
    """
    if row.get('representation') == 'history_relations':
        ports = row['objects'][0]['ports']
        latest = {p: 'in' for p in ports}
        boxes, wires = {'in': dict(col=0)}, {}
        for col, m in enumerate(row['maps'], 1):
            node = str(col)
            boxes[node] = dict(col=col, outs=set(m['passes'] + m['writes']))
            for p in m['reads']:
                wires.setdefault((latest[p], node), set()).add(p)
            for p in m['passes'] + m['writes']:
                latest[p] = node
        boxes['out'] = dict(col=len(row['maps']) + 1)
        for p in row['outputs']:
            wires.setdefault((latest[p], 'out'), set()).add(p)
        guards = {str(i) for i, m in enumerate(row['maps'], 1) if 'guard' in m['relation'].lower()}
        return boxes, wires, guards, list(ports), list(row['outputs'])
    objects = {o['name']: o for o in row['objects']}
    fields = lambda o: o.get('fields') or o['state']
    rule = lambda m: m.get('assignments') or m['alpha']
    maps = chain(row)
    latest = {f: 'in' for f in fields(objects[maps[0]['src']])}
    boxes, wires, used = {'in': dict(col=0)}, {}, set()
    for col, m in enumerate(maps, 1):
        inputs = set(fields(objects[m['src']]))
        g = nx.Graph()
        for out, expr in rule(m).items():
            if expr.strip() == out and out in inputs:
                continue
            g.add_node(('o', out))
            # Every name not called as a function is a field or parameter, even S or gamma.
            names = {n: sp.Symbol(n) for n in re.findall(r'\b([A-Za-z_]\w*)\b(?!\s*\()', expr) + [out]}
            g.add_edges_from((('o', out), ('i', str(s))) for s in sp.sympify(expr, locals=names).free_symbols if str(s) in inputs)
        groups = sorted((c for c in nx.connected_components(g) if any(k == 'o' for k, _ in c)), key=lambda c: sorted(f for _, f in c))
        states = [c for c in groups if all(k == 'o' for k, _ in c)]
        groups = [c for c in groups if c not in states] + ([set().union(*states)] if states else [])
        if not groups:  # identity on coordinates: still one morphism, for example a change of evolution law
            groups = [{('o', f) for f in rule(m)} | {('i', f) for f in rule(m) if f in inputs}]
        produced = {}
        for k, c in enumerate(groups):
            box = f'{col}.{k}'
            boxes[box] = dict(col=col, outs={f for kind, f in c if kind == 'o'})
            for kind, f in sorted(c):
                if kind == 'i':
                    wires.setdefault((latest[f], box), set()).add(f)
                    used.add((latest[f], f))
            produced.update({f: box for f in boxes[box]['outs']})
        latest.update(produced)
    last = list(fields(objects[maps[-1]['dst']]))
    readout = list(row['outputs']) if set(row.get('outputs', ())) <= set(last) and row.get('outputs') else last
    for f in readout:
        wires.setdefault((latest[f], 'out'), set()).add(f)
        used.add((latest[f], f))
    boxes['out'] = dict(col=len(maps) + 1)
    discards = {b for b, d in boxes.items() if b not in ('in', 'out') and any((b, f) not in used for f in d['outs'])}
    return boxes, wires, discards, list(fields(objects[maps[0]['src']])), readout


def layout(boxes, wires, gap):
    """Layered layout. A wire that skips columns passes through placeholder slots, so it never runs behind a box."""
    route, size = {}, {b: 1. for b in boxes}
    for (a, b) in wires:
        if a == 'in' and boxes[b]['col'] > 1:
            continue
        stops = [a] + [(a, b, c) for c in range(boxes[a]['col'] + 1, boxes[b]['col'])] + [b]
        route[(a, b)] = stops
        size.update({d: .5 for d in stops[1:-1]})
    col = {n: boxes[n]['col'] if n in boxes else n[2] for n in size}
    edges = [(p, q) for stops in route.values() for p, q in zip(stops, stops[1:])]
    cols = {}
    for n in size:
        cols.setdefault(col[n], []).append(n)
    y = {n: 0. for n in size}
    for _ in range(6):
        for c in sorted(cols)[1:]:
            order = sorted(cols[c], key=lambda n: (np.mean([y[p] for p, q in edges if q == n] or [y[n]]), str(n)))
            total = sum(size[n] for n in order)
            at = -total/2
            for n in order:
                y[n] = gap*(at + size[n]/2)
                at += size[n]
    span = max(y.values()) - min(y.values()) if y else 0
    return y, route, span


def wire(ax, a, b, color=kit.INK, lw=.75):
    (x1, y1), (x2, y2) = a, b
    d = (x2 - x1)/2
    path = MPath([(x1, y1), (x1 + d, y1), (x2 - d, y2), (x2, y2)], [MPath.MOVETO] + [MPath.CURVE4]*3)
    ax.add_patch(PathPatch(path, fc='none', ec=color, lw=lw, zorder=1))


def label(fields, keep=1):
    fields = sorted(fields, key=lambda f: (len(f), f))
    return ', '.join(symbol(f) for f in fields[:keep]) + (', …' if len(fields) > keep else '')


def panel(ax, row, x0, y0, step=15, gap=6.5, w=6.4, h=4.4, new=(), moved=()):
    """new holds the columns with a new morphism; moved holds the columns whose target object is new or changed."""
    boxes, wires, discards, sources, readout = circuit(row)
    y, route, span = layout(boxes, wires, gap)
    n = len(row['maps'])
    # Green runs light to dark over the whole composition; yellow runs light to dark over the new maps only.
    lo, hi = (min(new), max(new)) if new else (0, 1)
    X = lambda node: x0 + step*(boxes[node]['col'] if node in boxes else node[2])
    for stops in route.values():
        start = boxes[stops[0]]['col'] if stops[0] in boxes else 0
        colour = YELLOW if start in moved else kit.INK
        points = [(X(stops[0]) + (0 if stops[0] == 'in' else w/2), y0 + y[stops[0]])]
        for d in stops[1:-1]:
            points += [(X(d) - w/2, y0 + y[d]), (X(d) + w/2, y0 + y[d])]
        points.append((X(stops[-1]) - (0 if stops[-1] == 'out' else w/2), y0 + y[stops[-1]]))
        for i in range(0, len(points) - 1):
            if i % 2:
                kit.line(ax, [points[i], points[i + 1]], color=colour)
            else:
                wire(ax, points[i], points[i + 1], colour)
    for (a, b), fields in wires.items():  # an input of the composition read first by a later map: a named green stub
        if a == 'in' and boxes[b]['col'] > 1:
            bx, by = X(b) - w/2, y0 + y[b] - h/2 + .9
            kit.line(ax, [(bx - 2.6, by), (bx, by)], color=GREEN)
            kit.port(ax, bx - 2.6, by, color=GREEN, r=.55)
            kit.text(ax, bx - 2.6, by - 1.6, label(fields), 5.2, zorder=4, bbox=dict(fc='white', ec='none', pad=.4))
    for b in discards:  # outputs used only in an admissibility condition end in a bar
        bx, by = X(b) + w/2, y0 + y[b] + h/2 - .9
        kit.line(ax, [(bx, by), (bx + 1.8, by)])
        kit.line(ax, [(bx + 1.8, by - .7), (bx + 1.8, by + .7)])
    for b, d in boxes.items():
        if b in ('in', 'out'):
            continue
        green = tint(GREEN, .23 + .52*(d['col'] - 1)/max(n - 1, 1))
        colour = tint(YELLOW, .35 + .65*(d['col'] - lo)/max(hi - lo, 1)) if d['col'] in new else green
        ax.add_patch(FancyBboxPatch((X(b) - w/2, y0 + y[b] - h/2), w, h, boxstyle='round,pad=0,rounding_size=.9',
                                    fc=colour, ec='none', zorder=3))
        # Morphism name in the box, object name on the wire it produces.
        column = sorted((k for k in boxes if boxes[k]['col'] == d['col']), key=lambda k: y[k])
        name = f"{d['col']}" if len(column) == 1 else f"{d['col']},{column.index(b) + 1}"
        kit.text(ax, X(b), y0 + y[b], f'$\\alpha_{{{name}}}$', 6, zorder=4)
        kit.text(ax, X(b) + w/2 + .4, y0 + y[b] - 1.2, symbol(min(d['outs'], key=lambda f: (len(f), f))), 4.4,
                 ha='left', zorder=2)
    kit.text(ax, X('in') - 1.2, y0, label(sources, 2), 7, ha='right')
    kit.terminal(ax, X('out'), y0 + y['out'], r=1.3)
    disc = YELLOW if n in set(new) | set(moved) else tint(GREEN, .75)  # a mutated readout is yellow
    ax.patches[-1].set_facecolor(disc); ax.patches[-1].set_edgecolor(disc)
    kit.text(ax, X('out') + 2.2, y0 + y['out'], label(readout, 2), 7, ha='left')


def legend(ax, y, mutation):
    """Wrap the legend below the diagrams to fit the available width."""
    items = ([('box', (GREEN, .23, .75), 'Retained morphism'), ('box', (YELLOW, .35, 1), 'New morphism'),
              ('line', YELLOW, 'New or changed object')] if mutation else [('box', (GREEN, .23, .75), 'Morphism')])
    items += [('tensor', None, 'Parallel coordinate maps'), ('compose', None, r'Composition $\circ$'),
              ('bar', None, 'Domain predicate'), ('stub', None, 'Identity wire from source'), ('disc', None, 'Codomain')]
    x = 4
    for kind, colour, text in items:
        width = len(re.sub(r"\$.*?\$", "x", text))  # a math symbol takes about one character
        if x + (4.4 if kind == "box" else 0) + 8 + 1.2*width > 180:
            x, y = 4, y + 6
        if kind == 'box':  # three steps of the ramp, as in the registry legend
            base, lo, hi = colour
            for i in range(3):
                ax.add_patch(FancyBboxPatch((x + 3.4*i, y - 1.4), 2.8, 2.8, boxstyle='round,pad=0,rounding_size=.5',
                                            fc=tint(base, lo + (hi - lo)*i/2), ec='none'))
            x += 4.4
        elif kind == 'tensor':
            for dy in (-1.75, .35):
                ax.add_patch(FancyBboxPatch((x, y + dy), 6, 1.4, boxstyle='round,pad=0,rounding_size=.4', fc=tint(GREEN, .5), ec='none'))
        elif kind == 'compose':
            kit.line(ax, [(x + 2, y), (x + 4, y)])
            for dx in (0, 4):
                ax.add_patch(FancyBboxPatch((x + dx, y - 1.2), 2, 2.4, boxstyle='round,pad=0,rounding_size=.4', fc=tint(GREEN, .5), ec='none'))
        elif kind == 'line':
            kit.line(ax, [(x, y), (x + 6, y)], color=colour)
        elif kind == 'bar':
            kit.line(ax, [(x, y), (x + 5, y)]); kit.line(ax, [(x + 5, y - .7), (x + 5, y + .7)])
        elif kind == 'stub':
            kit.line(ax, [(x + 1, y), (x + 6, y)], color=GREEN); kit.port(ax, x + 1, y, color=GREEN, r=.55)
        else:
            kit.terminal(ax, x + 3, y, r=1.3)
            disc = YELLOW if mutation else tint(GREEN, .75)
            ax.patches[-1].set_facecolor(disc); ax.patches[-1].set_edgecolor(disc)
        kit.text(ax, x + 8, y, text, 6.5, ha='left')
        x += 12 + 1.2*width


def figure(panels, path, mutation=False, status=None, commuting=False):
    """Draw one diagram per panel (bold title, plain subtitle, candidate, (new columns, moved columns)).

    status marks the first panel as passed, failed or open; commuting adds the commuting square. Returns what was drawn.
    """
    import matplotlib.pyplot as plt
    plan, y = [], 6
    for title, subtitle, row, (new, moved) in panels:
        boxes, wires, *_ = circuit(row)
        ys, _, _ = layout(boxes, wires, 6.5)
        centre = y + 7 - min(ys.values())
        plan.append((title, subtitle, row, (new, moved), y, centre))
        y = centre + max(ys.values()) + 11
    fig, page = kit.page(183, y + 10)
    legend(page, y - 2, mutation)
    for title, subtitle, row, (new, moved), top, centre in plan:
        kit.text(page, 4, top, title, 7.5, ha='left', weight='bold')
        if subtitle:
            kit.text(page, 30, top, subtitle, 7.5, ha='left')
        panel(page, row, 24, centre, step=min(15, 132/(len(row['maps']) + 1)), new=new, moved=moved)
    if status:
        x = 8 + 1.55*len(plan[0][0])
        kit.check(page, x, plan[0][4], 1.6, status)
        if commuting:
            kit.mark(page, x + 6, plan[0][4], 5)
    fig.savefig(path, dpi=400, facecolor='white', bbox_inches='tight', pad_inches=.08)
    plt.close(fig)
    return dict(panels=[dict(title=title, path=[m['name'] for m in chain(row)], new=sorted(new), moved=sorted(moved))
                        for title, _, row, (new, moved), _, _ in plan])


def changed(child, *parents):
    """Columns whose morphism (its non-identity assignments) is in no parent, and columns whose target object is new or changed."""
    equations = lambda m: json.dumps({k: v for k, v in m['assignments'].items() if v.strip() != k}, sort_keys=True)
    known = {equations(m) for p in parents for m in p['maps']}
    objects = {o['name']: o for p in parents for o in p['objects']}
    mine = {o['name']: o for o in child['objects']}
    path = chain(child)
    return ({c for c, m in enumerate(path, 1) if equations(m) not in known},
            {c for c, m in enumerate(path, 1) if objects.get(m['dst']) != mine[m['dst']]})


def map_graph(candidate, parents=(), provenance=None):
    """Derive map dependencies and independent coordinate blocks from the recorded laws."""
    from formalgen.composition import digest
    lookup = {m['name']:m for m in candidate['maps']}
    maps = [lookup[name] for name in candidate['path']] if candidate.get('path') else candidate['maps']
    objects = {o['name']: o for o in candidate['objects']}
    history = candidate.get('representation') == 'history_relations'
    fields = lambda o: o.get('ports', o.get('fields', o.get('state', {})))
    rules = lambda m: m.get('assignments', m.get('alpha', {}))
    def signature(m):
        if 'relation' in m:
            return {k:m[k] for k in ('reads','writes','passes','relation')}
        return {k:v for k,v in rules(m).items() if v.strip() != k}, m.get('alpha_env', {})
    parent_laws = [[signature(m) for m in p['maps']] for p in parents]
    if provenance is not None:
        assert provenance['candidate_sha256'] == digest(candidate), 'Provenance belongs to another candidate'
    latest = {f:'input' for f in fields(objects[maps[0]['src']])}
    interfaces = {}
    nodes = {'input':dict(col=0,outputs=list(latest))}
    edges, records = {}, []
    for col,m in enumerate(maps,1):
        name, source = m['name'], objects[m['src']]
        if history:
            reads, writes = set(m['reads'] + m['passes']), set(m['writes'] + m['passes'])
            params = sorted(set(re.findall(r'\b[A-Za-z_]\w*\b',m['relation'])) & candidate.get('params',{}).keys())
            groups = [writes]
        else:
            latest = interfaces.setdefault(m['src'],{f:'input' for f in fields(source)})
            assignments = rules(m)
            writes = {f for f,e in assignments.items() if e.strip() != f or f not in latest}
            # Keep explicit identity maps, including a final identity readout.
            writes = writes or set(assignments)
            names = set(re.findall(r'\b[A-Za-z_]\w*\b',' '.join(assignments[f] for f in writes)))
            reads = names & latest.keys()
            params = sorted((names & candidate.get('params',{}).keys()) - reads)
            dependencies = {f:set(re.findall(r'\b[A-Za-z_]\w*\b',assignments[f])) & latest.keys() for f in writes}
            connected = nx.Graph()
            for f in sorted(writes):
                connected.add_node(('output',f))
                connected.add_edges_from((('output',f),('input',x)) for x in sorted(dependencies[f]))
            groups = [{f for kind,f in group if kind=='output'} for group in nx.connected_components(connected)]
            constants = [g for g in groups if not any(dependencies[f] for f in g)]
            groups = [g for g in groups if g not in constants] + ([set().union(*constants)] if constants else [])
            if all(assignments[f].strip()==f for f in assignments):
                groups = [writes]
        law = signature(m)
        kind = ('unclassified' if not parents else 'retained' if law in parent_laws[0] else
                'transferred' if any(law in p for p in parent_laws[1:]) else 'added')
        if provenance is not None:
            kind = provenance['roles'][name]
        produced = {}
        for k,outputs in enumerate(sorted(groups,key=lambda g:sorted(g))):
            node = f'{col}.{k}'
            required = reads if history else set().union(*(dependencies[f] for f in outputs))
            fixed = params if history else sorted((set(re.findall(r'\b[A-Za-z_]\w*\b',' '.join(assignments[f] for f in outputs))) & candidate.get('params',{}).keys()) - required)
            node_kind = kind
            if parents and provenance is None and not history:
                laws = {f:assignments[f] for f in outputs if assignments[f].strip()!=f}
                matches = [any(all(rules(parent_map).get(f)==expr for f,expr in laws.items()) for parent_map in p['maps']) for p in parents]
                node_kind = 'retained' if matches[0] else 'transferred' if any(matches[1:]) else 'added'
            nodes[node] = dict(col=col,map=name,outputs=sorted(outputs),reads=sorted(required),parameters=fixed,kind=node_kind)
            for field in sorted(required):
                edges.setdefault((latest[field],node),set()).add(field)
            produced.update({f:node for f in outputs})
        if history:
            latest.update(produced)
        else:
            latest = {f:produced[f] if f in produced else latest[f] for f in fields(objects[m['dst']])}
            interfaces[m['dst']] = latest
        records.append(dict(name=name,src=m['src'],dst=m['dst'],kind=kind,
                            reads=sorted(reads),writes=sorted(writes),parameters=params,
                            environment=m.get('alpha_env',{})))
    declared = candidate.get('outputs')
    outputs = list(declared) if declared and 'alpha' not in declared else list(latest)
    for field in outputs:
        edges.setdefault((latest[field],'output'),set()).add(field)
    nodes['output'] = dict(col=len(maps)+1,outputs=outputs)
    map_edges = {}
    for (a,b),fs in edges.items():
        pair = nodes[a].get('map',a),nodes[b].get('map',b)
        map_edges.setdefault(pair,set()).update(fs)
    return dict(candidate_sha256=digest(candidate),maps=records,
                connections=[dict(source=a,target=b,fields=sorted(fs)) for (a,b),fs in sorted(map_edges.items())],
                nodes=nodes,wires=[dict(source=a,target=b,fields=sorted(fs)) for (a,b),fs in sorted(edges.items())],
                inputs=list(fields(objects[maps[0]['src']])),outputs=outputs,
                objects=candidate['objects'],parameters=candidate.get('params',{}),
                conditions=candidate.get('conditions',[]),
                parent_sha256=[digest(p) for p in parents],
                provenance=provenance,
                scope='Assignment dependencies along the declared path, or maps in record order when no path is supplied. '
                      'Each static map reads its source object; history relations use their declared ports. Identity carries retain their producer. '
                      'Object domains and evolution laws remain in the record; no new factorization is asserted.')


def field_labels(fields):
    """Compress repeated suffixes and numeric indices without dropping fields."""
    terms = [dict(label=f,fields=[f]) for f in sorted(fields)]
    for pattern in (r'(.*_)([^_]+)()',r'([^0-9{]*)([0-9]+)(.*)'):
        groups, unchanged = {}, []
        for term in terms:
            match = re.fullmatch(pattern,term['label'])
            if match:
                a,b,c = match.groups()
                groups.setdefault((a,c),[]).append((b,term))
            else:
                unchanged.append(term)
        terms = unchanged
        for (a,c),group in groups.items():
            if len(group) == 1:
                terms.append(group[0][1])
            else:
                terms.append(dict(label=a+'{'+','.join(b for b,_ in group)+'}'+c,
                                  fields=sorted(f for _,t in group for f in t['fields'])))
    return sorted(terms,key=lambda t:t['fields'])


def map_figure(candidate, path, *, parents=(), provenance=None):
    """Draw model-derived coordinate blocks with the bundled wires of Figures 2c and 3a."""
    from matplotlib.patches import Circle
    from matplotlib.font_manager import FontProperties
    from matplotlib.mathtext import MathTextParser
    import matplotlib.pyplot as plt
    graph = map_graph(candidate,parents,provenance)
    nodes, n = graph['nodes'], len(graph['maps'])
    edges = {(e['source'],e['target']):e['fields'] for e in graph['wires']}
    parser, font = MathTextParser('path'), FontProperties(size=8)

    def text(fields):
        terms = field_labels(fields)
        labels = []
        for term in terms:
            head,*tail = term['label'].split('_')
            match = re.fullmatch(r'([A-Za-z]+)(.*)',head)
            if match:
                base,index = match.groups()
                base = GREEK.get(base, '\\'+base if base in ('Theta','Phi','Omega','Sigma','Gamma','Lambda','Xi','Pi','Psi') else base)
                if index:
                    tail.insert(0,index)
                # The braces enumerate coordinates, while the outer subscript braces group TeX.
                label = base + ('_{'+','.join(s.replace('{',r'\{').replace('}',r'\}') for s in tail)+'}' if tail else '')
                term['math'] = '$'+label+'$'
            else:
                term['math'] = term['label']
            labels.append(term['math'])
        lines = ['']
        for label in labels:
            joined = ', '.join(filter(None,[lines[-1],label]))
            if lines[-1] and parser.parse(joined,dpi=72,prop=font).width*kit.PT > 23:
                lines.append(label)
            else:
                lines[-1] = joined
        return '\n'.join(lines),terms

    carried = {a:sorted({f for (source,target),fs in edges.items() if source==a for f in fs}) for a in nodes}
    for a,d in nodes.items():
        d['unused'] = sorted(set(d['outputs'])-set(carried[a])) if a!='output' else []
    captions = {a:text(carried[a] or d['outputs'])[0] for a,d in nodes.items() if a!='output'}
    measure = lambda s: max((parser.parse(line,dpi=72,prop=font).width*kit.PT for line in s.split('\n')),default=0)
    label_heights = {a:3.5*len(captions.get(a,'').split('\n')) for a in nodes}
    heights = {a:max(8,label_heights[a]+5) for a in nodes}
    xs = {0:6.}
    for col in range(n+1):
        widest = max((measure(captions[a]) for a in captions if nodes[a]['col']==col),default=0)
        xs[col+1] = xs[col] + max(24,widest+13)
    routes, sizes = {}, {a:heights[a] for a in nodes}
    for source in nodes:
        targets = [b for a,b in edges if a==source]
        if not targets:
            continue
        last = max(targets,key=lambda b:(nodes[b]['col'],b))
        stops = [source]+[(source,last,c) for c in range(nodes[source]['col']+1,nodes[last]['col'])]+[last]
        routes[source,last] = stops
        sizes.update({slot:2.0 for slot in stops[1:-1]})
    columns = {}
    for a in sizes:
        columns.setdefault(nodes[a]['col'] if a in nodes else a[2],[]).append(a)
    links = [(a,b) for stops in routes.values() for a,b in zip(stops,stops[1:])]
    ys = {a:0. for a in sizes}
    for _ in range(6):
        for col,members in sorted(columns.items()):
            order = sorted(members,key=lambda a:(np.mean([ys[p] for p,q in links if q==a]+[ys[p] for p,q in edges if q==a] or [ys[a]]),str(a)))
            at = -(sum(sizes[a] for a in order)+2*(len(order)-1))/2
            for a in order:
                ys[a] = at+sizes[a]/2
                at += sizes[a]+2
    for a in nodes:
        if a!='output':
            ys[a] += label_heights[a]/2
    header = 12 + max(3.5*len(text(m['parameters'])[0].split('\n'))+3*len(wrap(m['name'].replace('_',' '),18)) for m in graph['maps'])
    top = min(ys[a]-sizes[a]/2 for a in ys)
    ys = {a:y-top+header+7 for a,y in ys.items()}
    bottom = max(ys[a]+sizes[a]/2 for a in ys)
    width = xs[n+1]+8
    notes = ['Dots copy the labelled tuple. Destinations select the fields they read. Bars mark unused outputs.',
             'Green retained or unclassified. Pale yellow transferred. Yellow added or changed. Parameters in green.']
    notes = ['\n'.join(wrap(note,max(24,int((width-8)/1.5)))) for note in notes]
    height = bottom+10+sum(4*len(note.split('\n'))+2 for note in notes)
    fig, ax = kit.page(width,height)
    x = lambda a: xs[nodes[a]['col'] if a in nodes else a[2]]
    ports = {}
    for target in nodes:
        sources = sorted([a for a,b in edges if b==target],key=lambda a:(ys[a],a))
        for i,source in enumerate(sources):
            ports[source,target] = ys[target]+(0 if len(sources)==1 else (1.5 if target=='output' else 3.5)*(i/(len(sources)-1)-.5))
    copies, trunks = [], []
    for (source,last),stops in routes.items():
        points = [(x(source)+(0 if source=='input' else 4),ys[source])]
        for slot in stops[1:-1]:
            points += [(x(slot)-4,ys[slot]),(x(slot)+4,ys[slot])]
        points.append((x(last)-(0 if last=='output' else 4),ports[source,last]))
        for i,(p,q) in enumerate(zip(points,points[1:])):
            kit.line(ax,[p,q],lw=.55) if i%2 else wire(ax,p,q,lw=.55)
        destinations = [b for a,b in edges if a==source]
        for target in destinations:
            if target==last:
                continue
            col = nodes[target]['col']
            bx = (xs[col-1]+xs[col])/2
            j = next(j for j,(p,q) in enumerate(zip(points,points[1:])) if p[0]<=bx<=q[0])
            p,q = np.array(points[j]),np.array(points[j+1])
            lo,hi = 0.,1.
            for _ in range(30):
                t = (lo+hi)/2
                xx = p[0]+(q[0]-p[0])*(1.5*t-1.5*t*t+t**3)
                if xx<bx:
                    lo=t
                else:
                    hi=t
            by = p[1] if j%2 else p[1]+(q[1]-p[1])*(3*t*t-2*t**3)
            wire(ax,(bx,by),(x(target)-(0 if target=='output' else 4),ports[source,target]),lw=.55)
            copies.append([float(bx),float(by)])
        trunks.append(dict(source=source,fields=carried[source],discarded=nodes[source]['unused'],
                           destinations=[dict(target=b,projection=edges[source,b]) for b in destinations]))
    for node,d in nodes.items():
        if node in ('input','output'):
            continue
        col = d['col']
        colour = YELLOW if d['kind']=='added' else tint(YELLOW,.45) if d['kind']=='transferred' else tint(GREEN,.25+.5*(col-1)/max(n-1,1))
        patch = FancyBboxPatch((x(node)-4,ys[node]-2.5),8,5,boxstyle='round,pad=0,rounding_size=.7',fc=colour,ec='none',zorder=4)
        patch.set_gid('node_'+node)
        ax.add_patch(patch)
        siblings = [a for a,v in nodes.items() if v['col']==col]
        sub = str(col) if len(siblings)==1 else f'{col},{int(node.split(".")[1])+1}'
        kit.text(ax,x(node),ys[node],r'$f_{'+sub+'}$',7.5,zorder=5)
        if d['unused']:
            yy = ys[node]+(1.5 if carried[node] else 0)
            kit.line(ax,[(x(node)+4,yy),(x(node)+7,yy)],lw=.55)
            kit.line(ax,[(x(node)+7,yy-.7),(x(node)+7,yy+.7)],lw=.55)
    for bx,by in copies:
        ax.add_patch(Circle((bx,by),.35,fc=kit.INK,ec='none',zorder=6))
    ax.add_patch(Circle((x('input'),ys['input']),.5,fc='white',ec=GREEN,lw=.6,zorder=6))
    ax.add_patch(Circle((x('output'),ys['output']),.9,fc=GREEN,ec='none',zorder=6,gid='output_marker'))
    kit.text(ax,x('output')+3,ys['output'],'$O$',9,ha='left')
    for node,caption in captions.items():
        kit.text(ax,x(node)+(2 if node=='input' else 5),ys[node]-2,caption,8,ha='left',va='bottom',zorder=7,
                 bbox=dict(fc='white',ec='none',pad=.2),linespacing=1.05)
    for col,m in enumerate(graph['maps'],1):
        name='\n'.join(wrap(m['name'].replace('_',' '),18))
        kit.text(ax,xs[col],5,r'$f_{'+str(col)+'}$',8,weight='bold')
        kit.text(ax,xs[col],9,name,7,va='top')
        kit.text(ax,xs[col],header,text(m['parameters'])[0],7,color=GREEN,va='bottom')
    yy = bottom+5
    for note in notes:
        kit.text(ax,4,yy,note,8,ha='left',va='top')
        yy += 4*len(note.split('\n'))+2
    for edge in graph['connections']+graph['wires']:
        edge['label'],edge['symbols'] = text(edge['fields'])
    graph.update(trunks=trunks,copy_junctions=copies,
                 layout=dict(width_mm=width,height_mm=height,output_markers=1,
                             positions={a:[float(x(a)),float(ys[a])] for a in nodes}))
    path = Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    fig.savefig(path,dpi=250,facecolor='white',bbox_inches='tight',pad_inches=.04)
    plt.close(fig)
    path.with_suffix('.json').write_text(json.dumps(graph,indent=2,ensure_ascii=False)+'\n')
    return graph


def dynamic(candidate, verification, path, title='Dynamic composition across scales'):
    """Draw an ODE chain with numbered rate laws and its verification status."""
    import matplotlib.pyplot as plt
    from matplotlib.backends.backend_pdf import PdfPages
    from matplotlib.mathtext import MathTextParser
    from formalgen.composition import digest
    path = Path(path)
    numbered = []
    for o in candidate['objects']:
        for state, row in o['state'].items():
            numbered.append(dict(number=len(numbered) + 1, where=o['name'], lhs=state, rhs=str(row['rate']), derivative=True))
    for m in candidate['maps']:
        for part in ('alpha', 'alpha_env'):
            for lhs, rhs in m.get(part, {}).items():
                numbered.append(dict(number=len(numbered) + 1, where=m['name'], lhs=lhs, rhs=str(rhs), derivative=False))
    bound = verification.get('candidate') == candidate or verification.get('candidate_sha256') == digest(candidate)
    accepted = verification.get('status') == 'passed' and bound
    state = 'accepted' if accepted else 'failed' if verification.get('status') == 'failed' else 'incomplete'
    figure([(title, '', candidate, ((), ()))], path, status={'accepted': 'ok', 'failed': 'failed'}.get(state, 'open'))

    def equation(row):
        lhs = r'\frac{d' + symbol(row['lhs'])[1:-1] + '}{dt}' if row['derivative'] else symbol(row['lhs'])[1:-1]
        try:
            text = '$' + lhs + ' = ' + sp.latex(sp.sympify(row['rhs'])) + '$'
            MathTextParser('path').parse(text)
            return text
        except Exception:
            return row['lhs'] + ' = ' + row['rhs']
    laws = path.with_name(path.stem + '_laws.pdf')
    with PdfPages(laws, metadata={'Title': title + ' · evolution laws'}) as pdf:
        for start in range(0, len(numbered), 40):
            page = plt.figure(figsize=(210 / 25.4, 297 / 25.4), facecolor='white')
            ax = page.add_axes([0, 0, 1, 1]); ax.set(xlim=(0, 210), ylim=(297, 0)); ax.axis('off')
            ax.text(12, 9, title + ' · evolution laws and maps', fontsize=9, weight='bold', va='center')
            for k, row in enumerate(numbered[start:start + 40]):
                ax.text(12, 22 + 6.5*k, f"({row['number']})", fontsize=7, va='center')
                ax.text(24, 22 + 6.5*k, equation(row), fontsize=8, va='center')
                ax.text(198, 22 + 6.5*k, row['where'].replace('_', ' '), fontsize=6.5, ha='right', va='center')
            pdf.savefig(page, facecolor='white'); plt.close(page)
    key = dict(status=state, accepted=accepted, candidate_sha256=digest(candidate),
               numbered_equations=numbered, appendix_pdf=str(laws.resolve()))
    path.with_name(path.stem + '_key.json').write_text(json.dumps(key, indent=2, ensure_ascii=False) + '\n')
    return path
