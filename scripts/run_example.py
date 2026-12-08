"""Verify the saved case, compare its outputs, draw its diagram, and write a test report."""
from math import isclose
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formalgen import composition, discovery, library, testing
from scripts.draw_diagram import draw


def run(folder, output, *, api=None, ccx='ccx'):
    case = library.read_case(folder)
    output = Path(output)
    proof = library.verify_case(folder, output/'proof')
    point = case['point']
    values = composition.evaluate_path(case['candidate'], point['parameters'], point['inputs'])
    reference = composition.evaluate_reference(case['reference'], point['parameters'], point['inputs'])
    assert all(isclose(values[k], v, rel_tol=1e-10, abs_tol=1e-10) for k, v in reference.items())
    composed = dict(candidate_sha256=case['manifest']['candidate_sha256'],
                    certificate_sha256=proof['certificate']['source_sha256'], values=values)
    composition.save(output/'composition.json', composed)
    for extension in ('png', 'pdf', 'svg'):
        draw(case['candidate'], output/('diagram.'+extension), provenance=case['provenance'])
    comparison = discovery.compare_outputs(values, case['workflow']['comparisons'])
    composition.save(output/'discovery.json', dict(candidate_sha256=composed['candidate_sha256'],
                     certificate_sha256=composed['certificate_sha256'], comparison=comparison))
    return testing.workflow(folder, output/'testing', proof=proof, api=api, ccx=ccx)


if __name__ == '__main__':
    result = run(ROOT/'examples/sunflower_bamboo', ROOT/'results/workflow')
    print('Live test '+result['status']+'; archived regression '+result['archived_baseline']['status'])
