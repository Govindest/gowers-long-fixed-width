"""Probe adjacent (3,3,3) and (3,3,4) core branches."""

from collections import Counter
from pathlib import Path
import json
import tempfile

from core_neighborhoods import check_graph, complete_peripheral_branches


def forms(coincident):
    # A=0 and B=1 are the centers, joined by a three-edge path.
    # A's other terminals are C=2 and D=3, each opposite A.
    # B's other terminals are E=4 opposite B and F=5 on B's side.
    # F may be C or D; by exchanging A's symmetric arms take F=C.
    sides = (0, 1, 1, 1, 0) + (() if coincident else (1,))
    paths = [(0,1,3), (0,2,3), (0,3,3), (1,4,3), (1,2 if coincident else 5,4)]
    edges = set()
    last_branch = len(sides) - 1
    for x, y, length in paths:
        for _ in range(length - 1):
            z = len(sides)
            sides += (1 - sides[x],)
            edges.add(tuple(sorted((x, z))))
            x = z
        edges.add(tuple(sorted((x, y))))
    for shape in complete_peripheral_branches(sides, edges, last_branch, len(sides)):
        c = {other for u, v in shape for point, other in ((u, v), (v, u)) if point == 2}
        d = {other for u, v in shape for point, other in ((u, v), (v, u)) if point == 3}
        # Groups C,D cannot share one of their off-path neighbors.
        if not c & d:
            yield shape


def main():
    with tempfile.TemporaryDirectory(prefix='gowers-five-three-four-') as temp:
        for coincident in (True, False):
            shapes = sorted(set(forms(coincident)), key=lambda x: (len(x), x))
            res = Counter()
            print(json.dumps({'coincident': coincident, 'patterns': len(shapes)}), flush=True)
            for shape in shapes:
                record = check_graph(shape, Path(temp))
                res[record['status']] += 1
                if record['status'] != 'UNSAT':
                    print(json.dumps(record), flush=True)
                    if record['status'] == 'SAT':
                        break
            print(json.dumps({'coincident': coincident, 'counts': res}), flush=True)


if __name__ == '__main__':
    main()
