#!/usr/bin/env python3
"""Check the Östergård–Pöllänen matrix file from Zenodo record 1230276."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import log
from pathlib import Path
import argparse

CHECKSUM = "9fa26b9a1120afd6b4baa7d75a5c2dc9d001f2315027ab82d4ae7d5a4a8cc99a"


def parse_grids(raw):
    symmetry = None
    for index, block in enumerate(raw.decode("ascii").split("\n\n")):
        lines = block.splitlines()
        if not lines:
            continue
        if lines[0].startswith("Symmetry:"):
            symmetry = lines[0].split(maxsplit=1)[1]
            continue
        rows = [line.split() for line in lines]
        size = len(rows)
        if symmetry is None or any(len(row) != size for row in rows):
            raise ValueError(f"Invalid square matrix in block {index}")
        points = sorted(
            (int(label, 36), row, col)
            for row, values in enumerate(rows)
            for col, label in enumerate(values)
            if label != "."
        )
        if any(label >= size for label, _, _ in points):
            raise ValueError(f"Label outside the grid in block {index}")
        yield index, symmetry, size, points


def support_size(points):
    return sum(len(set(axis)) for axis in zip(*points))


def comparable(points):
    return all(
        sum(x < y for x, y in zip(a, b)) >= 2
        or sum(x > y for x, y in zip(a, b)) >= 2
        for a, b in combinations(points, 2)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrices", type=Path)
    parser.add_argument(
        "--emit-corpus", action="store_true",
        help="emit all matrices above the cubic threshold for screen_tripod_companion.c",
    )
    args = parser.parse_args()
    raw = args.matrices.read_bytes()
    assert sha256(raw).hexdigest() == CHECKSUM
    grids = list(parse_grids(raw))
    if args.emit_corpus:
        for index, _, size, points in grids:
            if len(points) ** 2 > size ** 3:
                print(index, size, len(points))
                for point in points:
                    print(*point)
        return

    (index, symmetry, size, points), = [
        grid for grid in grids if grid[2] == 8 and len(grid[3]) == 23
    ]
    assert symmetry == "<r>"
    assert comparable(points)
    minima = tuple(min(map(support_size, combinations(points, d))) for d in range(1, 7))
    assert minima == (3, 5, 7, 8, 10, 11)
    marginals = [tuple(sorted(Counter(axis).values())) for axis in zip(*points)]
    assert marginals == [(2, 3, 3, 3, 3, 3, 3, 3)] * 3
    assert len(points) ** 2 > size ** 3
    assert 3 ** (21 * 1513) * 2 ** (2 * 1513) > 23 ** (23 * 513)

    print(f"Block {index}, symmetry {symmetry}, side {size}, {len(points)} points")
    print("2-comparable:", comparable(points))
    print("Support minima, sizes 1 through 6:", minima)
    print("Marginals, sorted:", marginals)
    print("Uniform product exponent:", log(23) / log(8))
    print("Uniform type exponent:", log(23) / (log(23) - (21 * log(3) + 2 * log(2)) / 23))
    print("Uniform type exponent > 1.513: exact integer check passed")
    print("Points:", points)


if __name__ == "__main__":
    main()
