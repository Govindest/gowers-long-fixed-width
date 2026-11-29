"""Compare primary-source grids from arXiv:1609.08688v2 §3.3.

Run with Python 3. No network access is needed. Rows are transcribed from
the published version's grids, in most-positive to least-positive order.
Entries 0 represent empty cells.
"""
from itertools import combinations
from math import factorial, log, prod


GRIDS = {
    "ten_point_grid": (
        (0, 3, 0, 0, 4),
        (3, 0, 0, 4, 0),
        (0, 0, 0, 1, 2),
        (0, 1, 4, 0, 0),
        (1, 0, 2, 0, 0),
    ),
    "five_point_grid": (
        (0, 1, 3),
        (3, 0, 0),
        (1, 0, 2),
    ),
    "figure_2a": (
        (0, 0, 0, 0, 4, 0, 0, 8, 9),
        (0, 0, 0, 0, 3, 0, 0, 6, 7),
        (0, 0, 0, 0, 2, 8, 9, 0, 0),
        (0, 0, 0, 0, 1, 6, 7, 0, 0),
        (6, 7, 8, 9, 0, 0, 0, 0, 0),
        (0, 0, 3, 4, 0, 0, 0, 0, 5),
        (0, 0, 1, 2, 0, 0, 0, 5, 0),
        (3, 4, 0, 0, 0, 0, 5, 0, 0),
        (1, 2, 0, 0, 0, 5, 0, 0, 0),
    ),
    "figure_2b": (
        (0, 0, 1, 3, 4),
        (3, 4, 0, 0, 0),
        (0, 1, 0, 0, 2),
        (1, 0, 0, 2, 0),
    ),
}

RELAXED_SEED = {
    (1, 1, 1), (2, 1, 3), (4, 2, 3), (1, 2, 2), (3, 5, 2),
    (4, 5, 5), (2, 3, 5), (1, 3, 4), (4, 4, 4), (3, 4, 1),
}


def points(grid):
    return {
        (x, y, z)
        for y, row in enumerate(reversed(grid), start=1)
        for z, x in enumerate(row, start=1)
        if x
    }


def less_2(p, q):
    return sum(a < b for a, b in zip(p, q)) >= 2


def support_size(triples):
    return sum(len(set(coords)) for coords in zip(*triples))


def check_source_grids():
    assert points(GRIDS["ten_point_grid"]) == RELAXED_SEED
    expected = {
        "ten_point_grid": (3, 5, 7, 8, 10, 11),
        "five_point_grid": (3, 5, 7, 8, 9),
        "figure_2a": (3, 5, 7, 8, 9, 11),
        "figure_2b": (3, 5, 7, 8, 9, 11),
    }
    for name, grid in GRIDS.items():
        triples = points(grid)
        assert all(less_2(p, q) or less_2(q, p) for p, q in combinations(triples, 2))
        minima = tuple(
            min(map(support_size, combinations(triples, k)))
            for k in range(1, min(6, len(triples)) + 1)
        )
        assert minima == expected[name], (name, minima)
        print(name, len(triples), minima)
    p, q, r = (1, 3, 4), (3, 4, 1), (4, 2, 3)
    assert {p, q, r} <= RELAXED_SEED
    assert less_2(p, q) and less_2(q, r) and less_2(r, p)


def weighted_masses(a, b):
    weights = [a if x in (1, 4) else b for x, _, _ in sorted(RELAXED_SEED)]
    marginals = []
    for axis in range(3):
        mass = [
            sum(w for p, w in zip(sorted(RELAXED_SEED), weights) if p[axis] == x)
            for x in sorted({p[axis] for p in RELAXED_SEED})
        ]
        marginals.append(mass)
    return weights, marginals


def multinomial(counts):
    return factorial(sum(counts)) // prod(factorial(c) for c in counts)


def check_weighted():
    for a, b, t in [(2, 1, 20), (9, 5, 5)]:
        weights, marginals = weighted_masses(a, b)
        assert sorted(marginals[0]) == sorted((3 * a, 3 * a, 2 * b, 2 * b))
        assert all(sorted(m) == sorted((2 * a, *((a + b,) * 4))) for m in marginals[1:])
        m = multinomial([t * w for w in weights])
        side_product = prod(multinomial([t * v for v in m]) for m in marginals)
        assert m * m > side_product
        print("finite type length", t * sum(weights), "passes")

    weights, marginals = weighted_masses(9, 5)
    w = sum(weights)
    q = prod(v ** v for mass in marginals for v in mass)
    e = prod(v ** v for v in weights)
    assert w == 74 and q == 2**168 * 3**234 * 5**20 * 7**112 and e == 3**108 * 5**20
    # 3 H(edges) / sum H(axes) > 15157/10000, exactly after cancelling.
    assert 2**1401522 * 3**306738 * 7**1697584 > 5**296860 * 37**1144854
    entropy = lambda counts: -sum(v / w * log(v / w) for v in counts)
    exponent = 3 * entropy(weights) / sum(map(entropy, marginals))
    print(f"weighted exponent {exponent:.12f} > 15157/10000 (exact)")


if __name__ == "__main__":
    check_source_grids()
    check_weighted()
