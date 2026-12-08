"""Run CalculiX with specified test conditions and save its inputs and results."""
from copy import deepcopy
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from formalgen import composition as c


PROMPT = """Write self-contained CalculiX input decks for the supplied model and protocol.
Return JSON with decks (one complete input string per mesh, in order), assumptions
(a list), and scope (a string). Use the specified geometry, material, loads, units,
and node-set names exactly. Use the protocol's linear static C3D8 or C3D20R solids
and explicit connectivity with the specified element count. C3D20R connectivity may
continue onto a second line. Request *NODE PRINT
for each observation set, with RF and U in global coordinates. End at time 1.
Do not include external files, user routines, commands, or Python. Preserve the
physics during solver-error repair. Do not fit material properties to outputs.
If the protocol needs unsupported physics, return decks=[] and explain in scope.
"""

# External includes and user subroutines are outside this numerical experiment.
KEYWORDS = {
    'HEADING', 'NODE', 'ELEMENT', 'NSET', 'ELSET', 'MATERIAL', 'ELASTIC',
    'SOLID SECTION', 'BOUNDARY', 'STEP', 'STATIC', 'CLOAD', 'DLOAD',
    'NODE PRINT', 'EL PRINT', 'NODE FILE', 'EL FILE', 'END STEP', 'RIGID BODY', 'ORIENTATION',
}


def deck_errors(deck, mesh=None):
    cards = [line.strip().upper() for line in deck.splitlines()
             if line.strip().startswith('*') and not line.strip().startswith('**')]
    errors = [f'Unsupported card {line}' for line in cards
              if line.split(',')[0][1:].strip() not in KEYWORDS
              or re.search(r'\b(INPUT|FILE|USER|NLGEOM)\s*(=|,|$)', line.partition(',')[2])]
    if sum(line.split(',')[0] == '*STEP' for line in cards) != 1:
        errors.append('Exactly one linear static step is required')
    if '*END STEP' not in cards or '*STATIC' not in cards:
        errors.append('A complete static step is required')
    if mesh is not None:
        elements, connectivity = [], []
        width = {'C3D8': 9, 'C3D20R': 21}[mesh['element']]
        reading_elements = False
        for line in deck.splitlines():
            line = line.strip().upper()
            if not line or line.startswith('**'):
                continue
            if line.startswith('*'):
                if connectivity:
                    errors.append('Incomplete element connectivity')
                    connectivity = []
                reading_elements = line.split(',')[0] == '*ELEMENT'
                if reading_elements and not re.search(r'\bTYPE\s*=\s*' + re.escape(mesh['element']) + r'(,|$)', line):
                    errors.append('Element type differs from the frozen mesh')
            elif reading_elements:
                connectivity += [word.strip() for word in line.split(',') if word.strip()]
                if not all(word.isdigit() for word in connectivity) or len(connectivity) > width:
                    errors.append('Invalid explicit element connectivity')
                    connectivity = []
                elif len(connectivity) == width:
                    elements.append(connectivity[0])
                    connectivity = []
        if connectivity:
            errors.append('Incomplete element connectivity')
        if len(elements) != mesh['elements'] or len(set(elements)) != len(elements):
            errors.append(f'Expected {mesh["elements"]} distinct elements, found {len(set(elements))}')
    return errors


def read_dat(text, observation):
    """Read the last global displacement or external-force block for one set."""
    quantity = {'U': 'displacements', 'RF': 'forces'}[observation['variable']]
    pattern = (rf'(?im)^\s*{quantity}\s+\([^\n]+\)\s+for set\s+' +
               re.escape(observation['set']) + r'\s+and time\s+(\S+)\s*\n')
    blocks = list(re.finditer(pattern, text))
    if not blocks:
        raise ValueError('Missing output for ' + observation['set'])
    block = blocks[-1]
    time = float(block[1].replace('D', 'E'))
    if not math.isclose(time, 1., abs_tol=1e-8):
        raise ValueError('The solver did not reach time 1')
    rows = []
    for line in text[block.end():].splitlines():
        words = line.split()
        if len(words) == 4 and words[0].isdigit():
            rows.append((int(words[0]), float(words[observation['component']].replace('D', 'E'))))
        elif rows:
            break
    if not rows or len({node for node, _ in rows}) != len(rows) or not all(math.isfinite(v) for _, v in rows):
        raise ValueError('Missing, repeated, or nonfinite nodal output')
    values = [value for _, value in rows]
    return sum(values) if observation['reduction'] == 'sum' else sum(values)/len(values)


def replay(model, point, protocol, folder):
    """Recompute recorded solver readouts against the composed model predictions."""
    assert c.digest(model) == protocol['model_sha256'], 'Protocol belongs to another model'
    expected = c.evaluate_path(model, point['parameters'], point['inputs'])
    rows = []
    for run in protocol['runs']:
        data = (Path(folder)/run['file']).read_bytes()
        assert c.digest(data) == run['sha256'], 'Solver output changed'
        value = read_dat(data.decode(), protocol['observation']) * protocol['scale']
        error = value / expected[run['output']] - 1
        rows.append(dict(**run, observed=value, expected=expected[run['output']],
                         relative_error=error, passed=abs(error) <= protocol['rtol']))
    mesh_changes = {output: abs(group[-1]['observed']/group[-2]['observed']-1)
                    for output in expected
                    if len(group := [r for r in rows if r['output'] == output]) > 1}
    fine = {r['output']: r for r in rows}
    ratio_errors = {name: (fine[b]['observed']/fine[a]['observed'])/(expected[b]/expected[a])-1
                    for name, (a, b) in protocol['comparisons'].items()}
    passed = (all(abs(r['relative_error']) < protocol['rtol'] for r in fine.values())
              and all(abs(x) < protocol['rtol'] for x in ratio_errors.values())
              and all(x < protocol['mesh_rtol'] for x in mesh_changes.values()))
    return dict(status='passed' if passed else 'numerical_mismatch', rows=rows,
                mesh_changes=mesh_changes, ratio_errors=ratio_errors, fresh_solver_run=False)


def solve(deck, protocol, mesh, folder, executable, timeout_s):
    folder.mkdir()
    (folder/'model.inp').write_text(deck)
    errors = deck_errors(deck, mesh)
    result = dict(status='invalid_deck', errors=errors, deck_sha256=c.digest(deck), mesh=mesh)
    if errors:
        return result
    try:
        process = subprocess.run([executable, '-i', 'model'], cwd=folder,
            env=os.environ | {'OMP_NUM_THREADS': '1', 'CCX_NPROC_RESULTS': '1'},
            capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired as error:
        log = (error.stdout or b'') + (error.stderr or b'')
        (folder/'solver.log').write_bytes(log)
        return result | dict(status='solver_timeout', errors=[f'Solver exceeded {timeout_s} s'],
                             log_sha256=c.digest(log))
    log = process.stdout + process.stderr
    (folder/'solver.log').write_text(log)
    result.update(returncode=process.returncode, log_sha256=c.digest(log))
    if process.returncode or '*ERROR' in log.upper() or 'Job finished' not in log or not (folder/'model.dat').exists():
        return result | dict(status='solver_failed', errors=[log[-6000:]])
    data = (folder/'model.dat').read_text()
    try:
        values = {row['name']: read_dat(data, row) for row in protocol['observations']}
    except ValueError as error:
        return result | dict(status='invalid_output', errors=[str(error)])
    checks = {row['name']: abs(values[row['name']]-row['expected']) <= row['atol'] + row['rtol']*abs(row['expected'])
              for row in protocol['observations']}
    return result | dict(status='passed' if all(checks.values()) else 'numerical_mismatch',
                         values=values, checks=checks, dat_sha256=c.digest(data))


def run(model, protocol, output, *, decks=None, api=None, llm_model=c.MODEL,
        ccx='ccx', max_attempts=3, timeout_s=60):
    """Run supplied or LLM-generated input decks and compare outputs across meshes.

    Solver errors can trigger input-deck repair. Completed solves are compared
    with the fixed reference values and mesh tolerances.
    """
    if protocol['model_sha256'] != c.digest(model):
        raise ValueError('The numerical protocol belongs to another model')
    if len(protocol['meshes']) < 2 or not protocol['observations'] or max_attempts < 1:
        raise ValueError('Supply two meshes, observations, and at least one attempt')
    if any(m['element'] not in {'C3D8', 'C3D20R'} for m in protocol['meshes']):
        raise ValueError('This test stage supports explicit C3D8 and C3D20R solid meshes')
    if any(a['elements'] >= b['elements'] for a, b in zip(protocol['meshes'], protocol['meshes'][1:])):
        raise ValueError('Mesh element counts must increase')
    executable = shutil.which(str(ccx))
    if executable is None:
        raise FileNotFoundError('Install CalculiX and supply ccx on PATH or as an absolute path')
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix='test_', dir=output))
    model, protocol = deepcopy(model), deepcopy(protocol)
    c.save(folder/'model.json', model)
    c.save(folder/'protocol.json', protocol)
    version = subprocess.run([executable, '-v'], capture_output=True, text=True).stdout.strip()
    report = dict(status='unresolved', model_sha256=c.digest(model), protocol_sha256=c.digest(protocol),
        solver=version, solver_sha256=c.digest(Path(executable).read_bytes()),
        generation='supplied_decks' if decks is not None else 'llm', attempts=[],
        formal_acceptance=False, physical_validation=False,
        scope=protocol['scope'], folder=str(folder))
    prompt_protocol = {key: value for key, value in protocol.items() if key != 'observations'}
    prompt_protocol['observations'] = [{k: v for k, v in row.items() if k not in {'expected', 'atol', 'rtol', 'mesh_atol', 'mesh_rtol'}}
                                       for row in protocol['observations']]
    feedback = None
    for number in range(1, (1 if decks is not None else max_attempts)+1):
        attempt = folder/f'attempt_{number:02d}'
        attempt.mkdir()
        if decks is None:
            if api is None:
                raise ValueError('Supply decks for replay or an API client for generation')
            proposal = c.ask(api, {}, 'calculix', dict(model=model, protocol=prompt_protocol, feedback=feedback),
                             PROMPT, attempt, llm_model=llm_model, allow_empty_sources=True)
        else:
            proposal = dict(decks=list(decks), assumptions=protocol['assumptions'], scope=protocol['scope'])
        c.save(attempt/'proposal.json', proposal)
        if len(proposal['decks']) != len(protocol['meshes']):
            report.update(status='unsupported', reason=proposal['scope'])
            break
        runs = [solve(deck, protocol, mesh, attempt/f'mesh_{i:02d}', executable, timeout_s)
                for i, (deck, mesh) in enumerate(zip(proposal['decks'], protocol['meshes']))]
        record = dict(folder=attempt.name, runs=runs, assumptions=proposal['assumptions'], scope=proposal['scope'])
        report['attempts'].append(record)
        errors = [r for r in runs if r['status'] in {'invalid_deck', 'solver_failed', 'solver_timeout', 'invalid_output'}]
        if not errors:
            convergence = {row['name']: abs(runs[-1]['values'][row['name']]-runs[-2]['values'][row['name']]) <=
                row['mesh_atol'] + row['mesh_rtol']*abs(runs[-1]['values'][row['name']]) for row in protocol['observations']}
            report.update(mesh_checks=convergence, status='passed' if all(convergence.values()) and
                          all(r['status'] == 'passed' for r in runs) else 'numerical_mismatch')
        else:
            report['status'] = 'solver_failed'
            feedback = dict(previous_decks=proposal['decks'],
                            errors=[dict(status=r['status'], errors=r['errors']) for r in errors])
        c.save(attempt/'result.json', record)
        c.save(folder/'result.json', report)
        if not errors:
            break
    c.save(folder/'result.json', report)
    c.save(output/'result.json', report)
    return report


def workflow(folder, output, *, proof, api=None, ccx='ccx', llm_model=c.MODEL):
    """Test an accepted composition and return evidence for the next design revision."""
    from formalgen import library, verification
    case = library.read_case(folder)
    verification.accepted(proof, case['candidate'], case['reference'], {})
    model, output = case['candidate'], Path(output)
    baseline = replay(model, case['point'], case['test'], folder)
    jobs = {}
    if api is not None:
        for name, protocol in case['live']['cases'].items():
            jobs[name] = run(model, protocol, output/name, api=api, ccx=ccx,
                             llm_model=llm_model, timeout_s=case['live']['timeout_s'])
    statuses = {r['status'] for r in jobs.values()}
    comparisons = {}
    if jobs and statuses <= {'passed', 'numerical_mismatch'}:
        for name, rule in case['live']['comparisons'].items():
            value = lambda key: jobs[key]['attempts'][-1]['runs'][-1]['values'][rule['observable']]
            ratio = value(rule['after']) / value(rule['before'])
            passed = abs(ratio/rule['expected']-1) < rule['rtol']
            comparisons[name] = dict(observed=ratio, expected=rule['expected'], passed=passed)
            if not passed:
                statuses.add('numerical_mismatch')
    if api is None:
        status, target, action = 'awaiting_client', 'test', 'Supply an LLM client to generate and run the CalculiX inputs.'
    elif statuses == {'passed'}:
        status, target, action = 'passed', 'evidence', 'Retain the solver values, reference comparisons, and mesh checks with this model.'
    elif 'numerical_mismatch' in statuses:
        status, target, action = 'revision_required', 'composition', 'Inspect geometry, material laws, and boundary conditions in the generated decks before revising the composition.'
    elif 'unsupported' in statuses:
        status, target, action = 'unsupported', 'test', 'Check whether the model can be represented by the supported linear static solid elements.'
    else:
        status, target, action = 'test_failed', 'test', 'Inspect the saved solver errors and repair the input decks before rerunning.'
    feedback = dict(candidate_sha256=case['manifest']['candidate_sha256'],
                    certificate_sha256=proof['certificate']['source_sha256'], status=status,
                    target_stage=target, requested_action=action,
                    test_statuses={k: v['status'] for k, v in jobs.items()},
                    diagnostics={k: dict(reason=v.get('reason'), attempts=v['attempts'],
                                         observations=case['live']['cases'][k]['observations'],
                                         assumptions=case['live']['cases'][k]['assumptions'],
                                         mesh_checks=v.get('mesh_checks', {})) for k, v in jobs.items()},
                    test_plan_sha256=c.digest(case['live']), report='report.json',
                    comparisons=comparisons, unresolved=case['evidence']['limits'],
                    open_checks={k: v['open_check'] for k, v in case['evidence']['tests'].items() if 'open_check' in v},
                    requires_new_verification=target == 'composition')
    report = dict(candidate_sha256=feedback['candidate_sha256'],
                  mathematics=dict(status=proof['status'], schema=proof['schema'],
                                   certificate_sha256=feedback['certificate_sha256']),
                  reference_sha256=case['manifest']['reference_sha256'],
                  test_plan_sha256=c.digest(case['live']), status=status, archived_baseline=baseline,
                  live_tests=jobs, comparisons=comparisons, feedback=feedback,
                  formal_acceptance_changed=False, physical_validation=False)
    c.save(output/'report.json', report)
    c.save(output/'feedback.json', feedback)
    lines = ['Numerical test status is `'+status+'`.', '',
             'Candidate hash `'+feedback['candidate_sha256']+'`.', '',
             'Saved solver comparisons `'+baseline['status']+'`.', '',
             '| Test | Status | Evidence |', '|---|---|---|']
    lines += [f"| {name} | {r['status']} | [{name} result]({name}/result.json) |" for name, r in jobs.items()]
    if not jobs:
        lines.append('| Live test | Awaiting a configured client | No model call or new solve was made |')
    for name, job in jobs.items():
        protocol = case['live']['cases'][name]
        lines += ['', protocol['scope'], '', ' '.join(protocol['assumptions']), '']
        if job['attempts']:
            lines += ['| Mesh elements | Observable | Observed | Reference | Unit | Within tolerance |',
                      '|---|---|---|---|---|---|']
            for run_result in job['attempts'][-1]['runs']:
                for obs in protocol['observations']:
                    if obs['name'] in run_result.get('values', {}):
                        value = run_result['values'][obs['name']]
                        lines.append(f"| {run_result['mesh']['elements']} | {obs['name']} | {value:.8g} | {obs['expected']:.8g} | {obs['unit']} | {run_result['checks'][obs['name']]} |")
            lines += ['', '| Mesh comparison | Passed |', '|---|---|']
            lines += [f'| {key} | {value} |' for key, value in job.get('mesh_checks', {}).items()]
        if job.get('reason'):
            lines += ['', job['reason']]
    if comparisons:
        lines += ['', '| Endpoint comparison | Observed | Reference | Passed |', '|---|---|---|---|']
        lines += [f"| {key} | {row['observed']:.8g} | {row['expected']:.8g} | {row['passed']} |" for key, row in comparisons.items()]
    lines += ['', action, '', ' '.join(case['evidence']['limits']), '',
              ' '.join(feedback['open_checks'].values()), '',
              '[Full report](report.json) · [Framework feedback](feedback.json)', '']
    (output/'report.md').write_text('\n'.join(lines))
    return report
