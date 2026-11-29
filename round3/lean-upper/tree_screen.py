"""Screen admissible width-four trees for a strict uniform-label norm witness."""

from collections import Counter
from itertools import combinations_with_replacement, permutations
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round2/cycle-automaton"))
from tree_sat import encode_bipartite


def chronological_status(points):
    """0 = incomparable pair, 1 = cyclic, 2 = chronology exists."""
    indegrees = [0] * len(points)
    for i, p in enumerate(points):
        for j, q in enumerate(points[:i]):
            if sum(a < b for a, b in zip(p, q)) >= 2:
                indegrees[j] += 1
            elif sum(a > b for a, b in zip(p, q)) >= 2:
                indegrees[i] += 1
            else:
                return 0
    return 1 + (len(set(indegrees)) == len(points))


def check_adjacent_rows():
    """Classify the pair of degree-three rows and every leaf attachment."""
    labels = set(range(1, 5))
    bases = Counter()
    extensions = Counter()
    for low in range(1, 4):
        high = low + 1
        others = sorted(labels - {low, high})
        for shared, a, b, c, d in permutations(range(5)):
            leaves = (a, b, c, d)
            base = [(low, 0, shared), (high, 1, shared)]
            base += [(x, 0, z) for x, z in zip(others, leaves[:2])]
            base += [(x, 1, z) for x, z in zip(others, leaves[2:])]
            status = chronological_status(base)
            bases[status] += 1
            if status != 2:
                continue
            for rank in range(3):
                refined = [(x, y + (y >= rank), z) for x, y, z in base]
                for label in labels:
                    for leaf in leaves:
                        status = chronological_status(refined + [(label, rank, leaf)])
                        extensions[status] += 1
    assert bases == {0: 355, 2: 5}
    assert extensions == {0: 230, 1: 10}
    return {"adjacent_degree_three_rows": dict(bases), "leaf_extensions": dict(extensions)}


def path_tree(length, branches, long_leaf=False):
    """Even vertices are rows. Adjacent path vertices alternate axes."""
    edges = [(i, i + 1) for i in range(length)]
    parity = [i % 2 for i in range(length + 1)]
    for branch in branches:
        path_degree = 1 if branch in (0, length) else 2
        for leaf in range(3 - path_degree):
            q = len(parity)
            parity.append(1 - parity[branch])
            edges.append((branch, q))
            if long_leaf and branch == 0 and leaf == 0:
                edges.append((q, len(parity)))
                parity.append(parity[branch])
    return bipartition(edges, parity)


def tripod(lengths):
    edges = []
    parity = [0]
    for length in lengths:
        last = 0
        for _ in range(length):
            here = len(parity)
            edges.append((last, here))
            parity.append(1 - parity[last])
            last = here
    return bipartition(edges, parity)


def bipartition(edges, parity):
    sides = [Counter(), Counter()]
    for vertex, side in enumerate(parity):
        sides[side][vertex] = len(sides[side])
    places = [(sides[0][p], sides[1][q]) if parity[p] == 0
              else (sides[0][q], sides[1][p]) for p, q in edges]
    return len(sides[0]), len(sides[1]), places


def run_case(solver, left, right, name, shape, timeout):
    b, c, places = shape
    formula, decode, _, _, _ = encode_bipartite(b, c, places)
    with tempfile.TemporaryDirectory(prefix="gowers-spectral-") as directory:
        cnf = Path(directory) / "case.cnf"
        cnf.write_text(formula.dimacs())
        result = subprocess.run([solver, "-q", "-t", str(timeout), str(cnf)],
                                capture_output=True, text=True, timeout=timeout + 8)
    status = {0: "unknown", 10: "SAT", 20: "UNSAT"}.get(result.returncode)
    if status is None:
        raise RuntimeError(result.stderr)
    case = {"shape": name, "distances": [left, right], "widths": [4, b, c],
            "points": len(places), "status": status}
    if status == "SAT":
        model = {int(x) for line in result.stdout.splitlines() if line.startswith("v ")
                 for x in line[2:].split()}
        assert all(any(x in model for x in clause) for clause in formula.clauses)
        case["points_in_order"] = decode(model)
    print(json.dumps(case), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upto", type=int, default=0)
    parser.add_argument("--timeout", type=int, default=3)
    parser.add_argument("--solver", default=str(
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"))
    args = parser.parse_args()
    print(json.dumps(check_adjacent_rows()), flush=True)
    for left, right in combinations_with_replacement(range(3, args.upto + 1), 2):
        run_case(args.solver, left, right, "three branch vertices on a path",
                 path_tree(left + right, (0, left, left + right)), args.timeout)
    for length in range(3, args.upto + 1):
        run_case(args.solver, length, 0, "two branch vertices with an extended arm",
                 path_tree(length, (0, length), long_leaf=True), args.timeout)
    for lengths in [(2, 2, 3), (1, 3, 4), (1, 2, 6)]:
        run_case(args.solver, lengths[0], lengths[1:], "minimal overweight tripod",
                 tripod(lengths), args.timeout)


if __name__ == "__main__":
    main()
