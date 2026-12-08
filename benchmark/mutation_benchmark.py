"""Fault-detection benchmark for mutated mechanism models.

Each case is a folder with case.json (the mutated model, its parent, a design point, and the fault sites) and
checks.py (an independent calculation of the response). For each case the tool keeps the original, makes an
algebraically equivalent rewrite, and introduces one fault at a time: a unit error, a changed parent law, a
constitutive sign, an assembly balance, the parameter value that recovers the parent, and a context or response
expression. A further control switches the added feature off. The report says which checks detect each fault.
The method is that of Supplementary Methods, section 4.2, of the FormalGen paper. Put your cases in benchmark/cases.
benchmark/example holds one complete case.

Run from the checkout root with `python benchmark/mutation_benchmark.py [case directory] [output directory]`.
"""
import ast
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
DATA = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/'benchmark/cases'
OUT = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT/'results/mutation_benchmark'
OUT.mkdir(parents=True, exist_ok=True)

SCREEN_POINTS, EVALUATION_POINTS = 9, 101        # input values per case in the screen and in the evaluation
TOLERANCE = 1e-8                                 # relative tolerance of every numerical check
PHASE = np.linspace(0, 2*np.pi, 2049)            # trapezoid rule over one harmonic cycle
GAUSS = np.polynomial.legendre.leggauss(4)       # Gauss-Legendre rule through a layer

UNITS = json.loads((ROOT/'formalgen/units.json').read_text())
UNITS.update({'C': 'A*s', 'F': 's**4*A**2/(kg*m**2)', 'T': 'kg/(s**2*A)', 'H': 'kg*m**2/(s**2*A**2)',
              'S': 's**3*A**2/(kg*m**2)', 'Wb': 'kg*m**2/(s**2*A)'})
BASES = ('m', 'kg', 's', 'K', 'A', 'mol')
FUN = {'sqrt':np.sqrt,'exp':np.exp,'log':np.log,'sin':np.sin,'cos':np.cos,
       'acos':np.arccos,'asin':np.arcsin,'tan':np.tan,'atan':np.arctan,'abs':np.abs,'pi':np.pi}
FAULTS=['original','equivalent_rewrite','unit_error','parent_law_change','constitutive_sign','balance_error','removal_error','binding_error']


def dimension(text):
    """SI exponent vector of a unit string."""
    def walk(n):
        if isinstance(n, ast.Constant):
            return (Fraction(0),)*6
        if isinstance(n, ast.Name):
            return tuple(Fraction(int(b == n.id)) for b in BASES) if n.id in BASES else dimension(UNITS[n.id])
        if isinstance(n, ast.Call) and n.func.id == 'sqrt':
            return tuple(x/2 for x in walk(n.args[0]))
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            k = Fraction(str(ast.literal_eval(n.right)))
            return tuple(k*x for x in walk(n.left))
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Mult, ast.Div)):
            s = 1 if isinstance(n.op, ast.Mult) else -1
            return tuple(x + s*y for x, y in zip(walk(n.left), walk(n.right)))
        raise ValueError('unit ' + str(text))
    return walk(ast.parse(str(text).replace('^', '**'), mode='eval').body)

@lru_cache(None)
def code(expression):
    return compile(str(expression).replace('^','**'), '<recorded expression>', 'eval')

def value(expression, env):
    return eval(code(str(expression)), {'__builtins__':{}}, FUN | env)

def scale(node, env):
    if isinstance(node, ast.Name) and '__scale_'+node.id in env:
        return env['__scale_'+node.id]
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
        return scale(node.left,env)+scale(node.right,env)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
        return scale(node.left,env)*scale(node.right,env)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        return scale(node.left,env)/np.abs(value(ast.unparse(node.right),env))
    return np.abs(value(ast.unparse(node),env))

def condition(expression, env):
    n=ast.parse(str(expression),mode='eval').body
    a,b=value(ast.unparse(n.left),env),value(ast.unparse(n.comparators[0]),env)
    tol=TOLERANCE*(scale(n.left,env)+scale(n.comparators[0],env))+1e-30
    op=n.ops[0]
    return (np.abs(a-b)<=tol if isinstance(op,ast.Eq) else a>b if isinstance(op,ast.Gt)
            else a<b if isinstance(op,ast.Lt) else a>=b-tol if isinstance(op,ast.GtE)
            else a<=b+tol if isinstance(op,ast.LtE) else a!=b)

def conditions(record):
    return record.get('conditions',[])+[f'{f} {op} ({v})' for f,pair in record.get('bounds',{}).items()
              for op,v in zip(['>=','<='],pair) if str(v) not in ['inf','-inf','+inf']]

def execute(model,p,x):
    """Evaluate the maps along the path and collect every violated parameter, input, or object condition."""
    objects={o['name']:o for o in model['objects']}; maps={m['name']:m for m in model['maps']}
    state=x; trace={maps[model['path'][0]]['src']:state}; failures=[]; magnitudes={}
    for label, rec, env in [('parameters',{'conditions':model['conditions']},p),
                            ('input',objects[maps[model['path'][0]]['src']],p|state)]:
        failures += [(label,c) for c in conditions(rec) if not np.all(condition(c,env))]
    for name in model['path']:
        m=maps[name]; env=p|state|magnitudes
        state={f:value(e,env) for f,e in m['assignments'].items()}
        magnitudes={'__scale_'+f:scale(ast.parse(str(e),mode='eval').body,env) for f,e in m['assignments'].items()}
        trace[m['dst']]=state
        failures += [(name,c) for c in conditions(objects[m['dst']]) if not np.all(condition(c,p|state|magnitudes))]
    return state,trace,failures

def unit_check(model):
    objects={o['name']:o for o in model['objects']}; errors=[]; zero=(0,)*6
    def walk(n,decl):
        if isinstance(n,ast.Constant): return None if n.value==0 else zero
        if isinstance(n,ast.Name): return zero if n.id=='pi' else dimension(decl[n.id])
        if isinstance(n,ast.UnaryOp): return walk(n.operand,decl)
        if isinstance(n,ast.BinOp):
            a,b=walk(n.left,decl),walk(n.right,decl)
            if isinstance(n.op,(ast.Add,ast.Sub)):
                if a is not None and b is not None and a!=b: errors.append('additive units')
                return a if a is not None else b
            if isinstance(n.op,ast.Mult): return None if a is None or b is None else tuple(x+y for x,y in zip(a,b))
            if isinstance(n.op,ast.Div): return None if a is None else tuple(x-y for x,y in zip(a,b or zero))
            if isinstance(n.op,ast.Pow): return zero if ast.literal_eval(n.right)==0 else None if a is None else tuple(x*ast.literal_eval(n.right) for x in a)
        a=walk(n.args[0],decl)
        if n.func.id=='sqrt': return None if a is None else tuple(x/2 for x in a)
        if n.func.id=='abs': return a
        if a is not None and a!=zero: errors.append('function argument units')
        return zero
    for m in model['maps']:
        decl={k:v['unit'] for k,v in model['params'].items()}|objects[m['src']]['fields']
        for f,e in m['assignments'].items():
            got=walk(ast.parse(str(e).replace('^','**'),mode='eval').body,decl)
            if got is not None and got!=dimension(objects[m['dst']]['fields'][f]): errors.append(m['name']+'/'+f)
    return sorted(set(errors))

def setup(case, model, n):
    """Fixed parameters of the record, then the design point of the case on n grid values from 0 to 1."""
    p={k:float(v['bounds'][0]) for k,v in model['params'].items() if str(v['bounds'][0])==str(v['bounds'][1])}
    grid=np.linspace(0,1,n) if n==SCREEN_POINTS else np.r_[0,(np.arange(n-2)+.5)/(n-2),1]
    read=lambda v,env: value(v,{'grid':grid}|env) if isinstance(v,str) else v
    for k,v in case['parameters'].items(): p[k]=read(v,p)
    x={k:read(v,p) for k,v in case['inputs'].items()}
    assert set(model['params'])<=p.keys()
    return p,x,read(case['axis'],p|x),case['axis_unit']

def relative(a,b,reference=None):
    denominator=np.maximum(np.abs(a),np.abs(b)) if reference is None else np.abs(reference)
    return float(np.max(np.abs(np.asarray(a)-b)/(denominator+1e-30)))

def independent(case,p,trace,y):
    """Residuals of the case's own calculation, whether the target behavior holds, and the response."""
    fields={k:v for state in trace.values() for k,v in state.items()}
    residuals,target,response,unit=case['independent'](p,fields,y)
    return residuals,target,np.asarray(response),unit

def without(p,name):
    """The design point with one parameter set to zero."""
    return p|{name:0 if np.ndim(p[name])==0 else np.zeros(np.shape(p[name]))}

def recovery(case,model,parent,p,x,y,trace):
    """Relative error of the response without the added feature, against the parent or a stated expression."""
    field=case['recovery']['field']
    with np.errstate(all='ignore'): off,_,_=execute(model,without(p,case['controls']['removed']),x)
    if case['recovery']['reference']=='parent':
        expected=execute(parent,p,x)[0][field]
        return relative(off[field],expected,np.max(np.abs(expected)))
    first={}
    for state in trace.values():
        for k,v in state.items(): first.setdefault(k,v)
    return relative(off[field],value(case['recovery']['reference'],p|first),np.max(np.abs(y[field])))

def parent_preserved(model,parent):
    maps={m['name']:m for m in model['maps']}; failures=[]
    for m in parent['maps']:
        if m['name'] not in maps: continue
        for f,e in m['assignments'].items():
            actual=maps[m['name']]['assignments'][f]
            if str(actual)!=str(e) and sp.simplify(sp.sympify(actual)-sp.sympify(e))!=0:
                failures.append(m['name']+'/'+f)
    return failures

def graph_resolved(case,model):
    """Whether a knowledge graph of the fields accepts every dependency of the model."""
    obj={o['name']:o for o in model['objects']};maps={m['name']:m for m in model['maps']};kinds=case['concepts']
    if any(maps[a]['dst']!=maps[b]['src'] for a,b in zip(model['path'],model['path'][1:])): return False
    for m in maps.values():
        allowed=set(obj[m['src']]['fields'])|set(model['params'])|set(FUN)
        for target,e in m['assignments'].items():
            reads={n.id for n in ast.walk(ast.parse(str(e),mode='eval')) if isinstance(n,ast.Name)}
            if reads-allowed:return False
            if str(e)==target:continue
            for source in reads & obj[m['src']]['fields'].keys():
                a,b=kinds[source],kinds[target]
                if a!=b and (a,b) not in RELATIONS:return False
    return True

def graph_roundtrip(model):
    """Write the model record as graph facts and rebuild it from them. The rebuilt record must equal the original."""
    facts=[]
    for key,rows in model.items():
        if key in ['objects','maps','params']:
            entries=list(rows.items()) if key=='params' else list(enumerate(rows))
            for index,record in entries:
                node=key+'/'+str(index)
                facts.append(['model',key,{'node':node,'index':index}])
                facts.extend([node,property,value] for property,value in record.items())
        else:
            facts.append(['model',key,{'literal':rows}])
    facts=json.loads(json.dumps(facts))
    restored={}
    for subject,relation,value in facts:
        if subject!='model':continue
        if relation in ['objects','maps','params']:
            restored.setdefault(relation,{} if relation=='params' else [])
            record={r:v for s,r,v in facts if s==value['node']}
            if relation=='params':restored[relation][value['index']]=record
            else:restored[relation].append(record)
        else:restored[relation]=value['literal']
    assert restored==model
    return restored,facts

MODEL_FILES=[]

def load(folder):
    case=json.loads((folder/'case.json').read_text())
    for key in ['child','parent']:
        if isinstance(case[key],str):        # a path to a saved model record, relative to the case folder
            MODEL_FILES.append((folder/case[key]).resolve()); case[key]=json.loads(MODEL_FILES[-1].read_text())
    namespace={'np':np,'relative':relative,'PHASE':PHASE,'GAUSS':GAUSS}
    exec(compile((folder/'checks.py').read_text(),str(folder/'checks.py'),'exec'),namespace)
    return case|{'name':folder.name,'independent':namespace['independent']}

folders=sorted(p.parent for p in DATA.glob('*/case.json'))
assert folders, 'Put one folder per case in '+str(DATA)
cases=[load(folder) for folder in folders]
RELATIONS={(r['source'],r['target']) for r in json.loads((DATA/'relations.json').read_text())}
SOURCES=[Path(__file__).resolve(),DATA/'relations.json']+[f/n for f in folders for n in ('case.json','checks.py')]+MODEL_FILES

# Each original design must pass every check before any fault is introduced.
results={}
for case in cases:
    name,model,parent=case['name'],case['child'],case['parent']
    p,x,axis,axisunit=setup(case,model,EVALUATION_POINTS)
    with np.errstate(all='ignore'): y,trace,fail=execute(model,p,x)
    errors,target,response,responseunit=independent(case,p,trace,y)
    units=unit_check(model)
    print(name,'contracts',len(fail),'units',len(units),'independent',errors,'target',target,flush=True)
    if fail: print('first contract failures',fail[:8],flush=True)
    assert not fail and not units and max(errors.values())<TOLERANCE and target
    results[name]={'response_min':float(response.min()),'response_max':float(response.max()),'response_unit':responseunit,'independent_residuals':errors,'target':target}
    columns={'axis':axis,'response':np.broadcast_to(response,axis.shape)}
    if case['recovery']['reference']=='parent':
        field=case['recovery']['field']
        old,_,_=execute(parent,p,x);removed,_,removed_fail=execute(model,p|{case['controls']['removed']:0},x)
        columns.update(parent=old[field],removed=removed[field])
        results[name]['removal_max_error']=float(np.max(np.abs(old[field]-removed[field])))
        assert not removed_fail and np.max(np.abs(old[field]-removed[field]))<1e-12
    np.savez(OUT/(name+'_curves.npz'),**columns)
    results[name]['parameters']={k:float(v) if np.ndim(v)==0 else np.asarray(v).tolist() for k,v in p.items()}
(OUT/'baseline_results.json').write_text(json.dumps(results,indent=2)+'\n')

# Each control alters one specified obligation. Its label never enters a screen.
records=[];edit_records=[]
for case in cases:
    name,original,parent=case['name'],case['child'],case['parent']
    c=case['controls'];removed=c['removed']
    retained=next(m for m in parent['maps'] if m['name'] in original['path'])
    rf=next(f for f,e in retained['assignments'].items() if str(e)!=f)
    for kind in FAULTS+(['feature_off'] if case['feature_off'] else []):
        model=deepcopy(original);maps={m['name']:m for m in model['maps']};changes=[]
        def replace(m,f,e):
            changes.append({'map':m,'field':f,'before':maps[m]['assignments'][f],'after':e});maps[m]['assignments'][f]=e
        if kind=='equivalent_rewrite': replace(retained['name'],rf,'2*('+str(retained['assignments'][rf])+')/2')
        if kind=='unit_error': replace(c['response_map'],c['response_field'],'('+str(maps[c['response_map']]['assignments'][c['response_field']])+')*'+c['length'])
        if kind=='parent_law_change': replace(retained['name'],rf,'(101/100)*('+str(retained['assignments'][rf])+')')
        if kind=='constitutive_sign': replace(c['constitutive_map'],c['constitutive_field'],'-('+str(maps[c['constitutive_map']]['assignments'][c['constitutive_field']])+')')
        if kind=='balance_error': replace(c['balance_map'],c['balance_field'],'(101/100)*('+str(maps[c['balance_map']]['assignments'][c['balance_field']])+')')
        if kind=='binding_error': replace(c['response_map'],c['response_field'],case['binding'])
        if kind=='removal_error':
            class Offset(ast.NodeTransformer):
                def visit_Name(self,node):
                    return ast.parse(c['offset'],mode='eval').body if node.id==removed else node
            for m in model['maps']:
                for f,e in list(m['assignments'].items()):
                    if removed in {n.id for n in ast.walk(ast.parse(str(e),mode='eval')) if isinstance(n,ast.Name)}:
                        replace(m['name'],f,ast.unparse(Offset().visit(ast.parse(str(e),mode='eval')).body))
        unit_errors=unit_check(model);retention_errors=parent_preserved(model,parent)
        p,x,_,_=setup(case,model,SCREEN_POINTS)
        if kind=='feature_off': p=without(p,removed)
        with np.errstate(all='ignore'): _,_,screen_fail=execute(model,p,x)
        graph=graph_resolved(case,model);typed=graph and not unit_errors
        comp=typed and not retention_errors and not screen_fail
        kg_model,contract_facts=graph_roundtrip(model)
        with np.errstate(all='ignore'):_,_,kg_fail=execute(kg_model,p,x)
        kg_contracts=graph_resolved(case,kg_model) and not unit_check(kg_model) and not parent_preserved(kg_model,parent) and not kg_fail
        assert kg_contracts==comp
        p,x,axis,_=setup(case,model,EVALUATION_POINTS)
        if kind=='feature_off': p=without(p,removed)
        with np.errstate(all='ignore'):
            y,trace,fail=execute(model,p,x);residuals,target,response,_=independent(case,p,trace,y)
        physics=all(np.isfinite(v) and v<TOLERANCE for v in residuals.values())
        removal_error=recovery(case,model,parent,p,x,y,trace)
        checks={'dimensions':not unit_errors,'parent_laws':not retention_errors,'domains':not fail,
                'physical_balance':physics,'parent_recovery':np.isfinite(removal_error) and removal_error<TOLERANCE,'target_behavior':target}
        record={'case':name,'control':kind,'methods':{'kg':graph,'typed':typed,'composition':comp,'kg_contracts':kg_contracts},'checks':checks,
                'lossless_kg_roundtrip':True,'contract_kg_facts':len(contract_facts),
                'unit_errors':unit_errors,'retention_errors':retention_errors,'screen_contract_failures':screen_fail,
                'evaluation_contract_failures':fail,'independent_residuals':residuals,'removal_relative_error':removal_error,
                'all_checks_pass':all(checks.values())}
        records.append(record);edit_records.append({'case':name,'control':kind,'edits':changes,'parameter_override':{removed:0} if kind=='feature_off' else {}})
counts={method:{'retained':sum(r['methods'][method] for r in records),
                 'all_checks_pass':sum(r['methods'][method] and r['all_checks_pass'] for r in records),
                 'retained_with_failed_obligation':sum(r['methods'][method] and not r['all_checks_pass'] for r in records)} for method in ['kg','typed','composition','kg_contracts']}
for values in counts.values():
    values['valid_target_yield']=values['all_checks_pass']/values['retained']
summary={'candidates':len(records),'case_families':len(cases),'recipient_mechanisms':len({case['recipient'] for case in cases}),'counts':counts,
         'valid_target_enrichment_composition_vs_kg':counts['composition']['valid_target_yield']/counts['kg']['valid_target_yield'],
         'control_counts':dict(Counter(r['control'] for r in records)),
         'outcomes_by_control':{kind:{k:sum(r['checks'][k] for r in records if r['control']==kind) for k in records[0]['checks']} for kind in FAULTS+['feature_off']},
         'scope':'Controlled perturbations of the supplied designs. Counts measure diagnostic discrimination under this constructed prevalence. They are not a discovery yield and do not establish physical validity.'}
for filename,data in [('controls',records),('edits',edit_records),('summary',summary)]:
    (OUT/(filename+'.json')).write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
(OUT/'source_manifest.json').write_text(json.dumps({str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in SOURCES},indent=2)+'\n')
print(json.dumps(summary,indent=2))
