"""Store accepted compositions with their equations, diagrams, and Lean certificates."""

import json
from pathlib import Path
import shutil

from formalgen import composition as c

FILES = dict(diagram='composition.png', equations='composition_laws.pdf', certificate='certificate.lean')


def typed(value):
    """Remove evidence and reason fields from the mathematical records copied to the registry."""
    if isinstance(value, dict):
        return {k: typed(v) for k, v in value.items() if k not in ('evidence', 'reason')}
    return [typed(v) for v in value] if isinstance(value, list) else value


def publish(result, root, name, title=None):
    """Add one accepted composition to the registry with its diagram, equations and certificate."""
    from formalgen.verification import SCHEMA
    candidate, reference, _, verification, _ = c.result_records(result)
    assert result['accepted'] and verification['schema'] == SCHEMA
    folder, root = Path(result['folder']), Path(root)
    mathematical = json.loads((folder/'mathematical_reference.json').read_text())
    c.render_result(result)
    entry = root/'compositions'/name
    entry.mkdir(parents=True, exist_ok=True)
    for file in FILES.values():
        shutil.copy2(verification['certificate']['file'] if file == 'certificate.lean' else folder/file, entry/file)
    row = dict(name=name, title=title or name.replace('_', ' ').capitalize(),
               representation=result['representation'], scales=[scale['name'] for scale in reference['scales']],
               objects=typed(candidate['objects']), params=candidate.get('params', {}),
               conditions=candidate.get('conditions', []), maps=typed(candidate['maps']),
               outputs=mathematical.get('outputs') or mathematical['endpoint'],
               files={kind: f'compositions/{name}/{file}' for kind, file in FILES.items()})
    path = root/'registry.json'
    rows = json.loads(path.read_text()) if path.is_file() else []
    c.save(path, [r for r in rows if r['name'] != name] + [row])
    return entry


def replay(root, name, output):
    """Recompile one registry certificate with Lean and audit the axioms of every declaration."""
    from formalgen.verification import audit_certificate
    row = next(r for r in json.loads((Path(root)/'registry.json').read_text()) if r['name'] == name)
    Path(output).mkdir(parents=True, exist_ok=True)
    return audit_certificate(Path(root)/row['files']['certificate'], output)


def read_mutation(entry):
    """Check the saved mutation, reference, and certificate hashes."""
    entry = Path(entry)
    manifest = json.loads((entry/'manifest.json').read_text())
    for name, expected in manifest['files'].items():
        assert c.digest((entry/name).read_bytes()) == expected, 'Mutation artifact changed '+name
    claim = json.loads((entry/'claim.json').read_text())
    origin = json.loads((entry/'provenance.json').read_text())
    assert c.digest(claim['candidate']) == origin['candidate_sha256']
    assert c.digest(claim['reference']) == origin['reference_sha256']
    assert c.digest((entry/'composition.lean').read_bytes()) == origin['composition_certificate_sha256']
    assert manifest['mathematical_status'] == 'accepted'
    return manifest


def read_case(folder):
    """Load the case files and check their hashes against the manifest."""
    folder = Path(folder)
    manifest = json.loads((folder/'manifest.json').read_text())
    for name, expected in manifest['files'].items():
        assert c.digest((folder/name).read_bytes()) == expected, 'Case artifact changed '+name
    case = {name: json.loads((folder/(name+'.json')).read_text())
            for name in ('candidate', 'reference', 'workflow', 'point', 'test', 'live', 'evidence', 'provenance', 'proofs')}
    assert c.digest(case['candidate']) == manifest['candidate_sha256']
    assert c.digest(case['reference']) == manifest['reference_sha256']
    assert case['test']['model_sha256'] == manifest['candidate_sha256']
    return dict(manifest=manifest, **case)


def verify_case(folder, output):
    """Compile fresh mathematical obligations using the case's supplied proof terms."""
    from formalgen import verification
    case = read_case(folder)
    result = verification.verify(case['candidate'], case['reference'], {}, 'static_maps',
                                 output, proofs=case['proofs'])
    assert result['status'] == 'passed', result['errors']
    verification.accepted(result, case['candidate'], case['reference'], {})
    return result


def corpus_discovery(folder, candidate, hypothesis, prior):
    """Check the corpus-equivalence search after the mutation passes its behavior checks."""
    folder = Path(folder)
    result = dict(discovery_scope='corpus_relative', corpus_novelty='not_established', discovery_accepted=False)
    if not (folder/'corpus_screen.json').exists():
        return result
    screen = json.loads((folder/'corpus_screen.json').read_text())
    sources = json.loads((folder/'corpus_sources.json').read_text())
    assert screen['candidate_sha256'] == c.digest(candidate), 'Corpus screen belongs to another child'
    assert screen['hypothesis_sha256'] == c.digest(hypothesis), 'Corpus screen hypothesis changed'
    assert screen['papers'] == {k:s['pdf_sha256'] for k,s in sources.items()}, 'Corpus screen sources changed'
    norm = lambda text: ' '.join(text.split())
    matches = screen['matches']
    anchored = bool(sources) and all(m['source_id'] in sources and norm(m['quote'])
        and norm(m['quote']) in norm(sources[m['source_id']]['excerpt']) and m['relation']
        and isinstance(m['equivalent'], bool) for m in matches)
    covered = {m['source_id'] for m in matches} == set(sources)
    positive = any(m['equivalent'] for m in matches)
    positive |= any(m.get('equivalent') is True and m.get('source_id') in sources
                    for m in prior.get('comparisons', []))
    corpus = screen.get('corpus', {})
    frozen = bool(corpus.get('root') and (corpus.get('index_sha256') or corpus.get('pdfs')))
    if anchored and positive:
        result['corpus_novelty'] = 'equivalent_found'
    elif (anchored and covered and frozen and not screen.get('citation_or_coverage_failure')
          and screen['verdict'] == 'no_equivalent_found_in_screen'):
        result.update(corpus_novelty='no_equivalent_found_in_screen', discovery_accepted=True)
    return result
