"""Check all width-five branch-star profiles of total length at most eight."""

from collections import Counter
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


def check_profile(lengths, solver, work_directory):
    forms = patterns(lengths)
    all_clauses = 0
    proof_digest = sha256()
    for edges in forms:
        formula, _, _, _, _ = encode(edges)
        cnf_path = work_directory / 'branch.cnf'
        lrat_path = work_directory / 'branch.lrat'
        input_text = formula.dimacs()
        cnf_path.write_text(input_text)
        check = subprocess.run([
            str(solver), '-q', '--plain', '--no-binary', '--lrat',
            str(cnf_path), str(lrat_path),
        ], text=True, capture_output=True, timeout=12)
        if check.returncode != 20:
            raise ValueError(f'No UNSAT certificate for {lengths}, {edges}: {check.stdout!r}')
        all_clauses += check_rup(formula.clauses, lrat_path)
        proof_digest.update(input_text.encode())
        proof_digest.update(lrat_path.read_bytes())
    return {'lengths': lengths, 'patterns': len(forms),
            'learned_clauses': all_clauses, 'cnf_lrat_sha256': proof_digest.hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path, default=SOLVER)
    parser.add_argument('--cutoff', type=int, default=8, choices=range(3, 9))
    args = parser.parse_args()
    profiles = [lengths for lengths in combinations_with_replacement(range(1, 7), 3)
                if sum(lengths) <= args.cutoff]
    totals = Counter()
    with tempfile.TemporaryDirectory(prefix='gowers-five-rup-') as temp:
        for lengths in sorted(profiles, key=lambda form: (sum(form), form)):
            record = check_profile(lengths, args.solver, Path(temp))
            totals.update({k: record[k] for k in ('patterns', 'learned_clauses')})
            print(json.dumps(record), flush=True)
    print(json.dumps(dict(totals)), flush=True)


if __name__ == '__main__':
    main()
