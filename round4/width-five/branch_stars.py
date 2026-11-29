"""Test subdivided branch stars for width-five chronological realizations."""

from itertools import combinations_with_replacement
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'round3' / 'wider'))
from bicyclic import encode

SOLVER = Path.home() / '.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'


def star(distances):
    edges = []
    next_vertex = 1
    for distance in distances:
        tail = 0
        for _ in range(distance):
            edges.append((tail, next_vertex))
            tail = next_vertex
            next_vertex += 1
        for _ in range(2):
            edges.append((tail, next_vertex))
            next_vertex += 1
    return edges


def probe(distances):
    formula, decode, rows, columns, length = encode(star(distances))
    with tempfile.TemporaryDirectory(prefix='gowers-five-branch-star-') as temp:
        path = Path(temp) / 'query.cnf'
        path.write_text(formula.dimacs())
        check = subprocess.run([str(SOLVER), '-q', '-t', '2', str(path)], text=True,
                               capture_output=True, timeout=5)
    status = {0: 'unknown', 10: 'SAT', 20: 'UNSAT'}[check.returncode]
    record = {'distances': distances, 'status': status, 'edges': length}
    if status == 'SAT':
        model = {int(value) for line in check.stdout.splitlines() if line.startswith('v ')
                 for value in line[2:].split()}
        assert all(any(lit in model for lit in clause) for clause in formula.clauses)
        record['witness'] = decode(model)
    return record


if __name__ == '__main__':
    for distances in combinations_with_replacement(range(2, 7), 3):
        if sum(distances) < 12:
            print(json.dumps(probe(distances)), flush=True)
