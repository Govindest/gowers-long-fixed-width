"""Replay RUP certificates for the local discharging step at width five."""

from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

from branch_stars import SOLVER, encode
from check_rup import check_rup
from core_neighborhoods import patterns
from low_sum_pairs import double333, loops


def verify_family(description, graphs, solver, work):
    digest = sha256()
    clauses = 0
    for shape in sorted(set(graphs), key=lambda g: (len(g), g)):
        formula, _, _, _, _ = encode(shape)
        cnf = work / 'query.cnf'
        lrat = work / 'query.lrat'
        cnf_data = formula.dimacs()
        cnf.write_text(cnf_data)
        check = subprocess.run([
            str(solver), '-q', '--plain', '--no-binary', '--lrat',
            str(cnf), str(lrat),
        ], text=True, capture_output=True, timeout=20)
        if check.returncode != 20:
            raise ValueError(f'No refutation for {description}, {shape}: {check.stdout!r}')
        clauses += check_rup(formula.clauses, lrat)
        digest.update(cnf_data.encode())
        digest.update(lrat.read_bytes())
    print(json.dumps({'family': description, 'patterns': len(set(graphs)),
                      'learned_clauses': clauses, 'cnf_lrat_sha256': digest.hexdigest()}),
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path, default=SOLVER)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='gowers-five-discharging-') as work:
        for lengths in combinations_with_replacement(range(1, 8), 3):
            if sum(lengths) == 9:
                forms = patterns(lengths)
                if lengths == (3, 3, 3):
                    # The unique 21-edge tree has six fresh external
                    # ports, all extended by one edge.
                    survivors = [g for g in forms if len(g) == 21]
                    if len(survivors) != 1:
                        raise ValueError('Unexpected number of full tree templates')
                    forms = [g for g in forms if g not in survivors]
                verify_family(lengths, forms, args.solver, Path(work))
        verify_family('4-cycle with length-one stem', list(loops(1)), args.solver, Path(work))
        verify_family('two adjacent (3,3,3) branches', list(double333()), args.solver, Path(work))


if __name__ == '__main__':
    main()
