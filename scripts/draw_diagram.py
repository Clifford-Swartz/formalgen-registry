"""Draw the maps and field dependencies of a composition or mutation."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from formalgen import diagram


def draw(candidate, output, *, parents=(), provenance=None):
    return diagram.map_figure(candidate, output, parents=parents, provenance=provenance)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--parent', type=Path, action='append', default=[])
    parser.add_argument('--provenance', type=Path)
    args = parser.parse_args()
    def read(path):
        record = json.loads(path.read_text())
        return record.get('candidate', record)
    draw(read(args.candidate), args.output, parents=[read(p) for p in args.parent],
         provenance=json.loads(args.provenance.read_text()) if args.provenance else None)
    print(args.output)
