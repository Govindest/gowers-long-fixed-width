"""Exclude all shape pairs between branch sums nine and ten."""

from pathlib import Path
import argparse
import tempfile

from adjacent3334 import forms
from branch_stars import SOLVER
from core_neighborhoods import patterns
from verify_discharging import verify_family


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path, default=SOLVER)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='gowers-five-degree10-') as work:
        for lengths in ((1, 3, 6), (2, 3, 5)):
            verify_family(lengths, patterns(lengths), args.solver, Path(work))
        for coincident in (True, False):
            description = 'joint (3,3,3)-(3,3,4) with '
            description += 'one coincident terminal' if coincident else 'all distinct terminals'
            verify_family(description, list(forms(coincident)), args.solver, Path(work))


if __name__ == '__main__':
    main()
