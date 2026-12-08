"""Recompile every example certificate and audit its axiom dependencies."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formalgen.composition import save, digest
from formalgen.verification import audit_certificate


def replay(path):
    folder = ROOT/'results/proofs'/path.relative_to(ROOT/'examples').with_suffix('')
    folder.mkdir(parents=True, exist_ok=True)
    checked = audit_certificate(path, folder)
    save(folder/'verification.json', checked)
    print(str(path.relative_to(ROOT))+' '+('passed' if checked['passed'] else 'FAILED'), flush=True)
    return dict(file=str(path.relative_to(ROOT)),source_sha256=digest(path.read_bytes()),
                passed=checked['passed'],declarations=len(checked['axioms']))


if __name__ == '__main__':
    started = time.perf_counter()
    paths = sorted((ROOT/'examples').rglob('*.lean'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(replay, paths))
    save(ROOT/'results/proofs/replay.json', dict(passed=all(row['passed'] for row in rows),
        certificates=rows,wall_s=time.perf_counter()-started))
    assert all(row['passed'] for row in rows)
