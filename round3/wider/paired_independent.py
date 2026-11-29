"""Independent bounded check using weak rank assignments and topological deletion."""
from collections import Counter
from itertools import combinations, product

incidence = ((0, 0), (0, 1), (0, 2), (1, 0), (2, 0),
             (3, 1), (4, 2), (1, 3), (2, 4))
weak_orders = tuple(w for w in product(range(5), repeat=5)
                    if set(w) == set(range(max(w) + 1)))
axis_pairs = tuple(combinations(range(9), 2))


def compatible_orders(labels, axis):
    constraints = []
    for i, j in axis_pairs:
        if incidence[i][1 - axis] == incidence[j][1 - axis]:
            a, b = incidence[i][axis], incidence[j][axis]
            if labels[i] > labels[j]:
                a, b = b, a
            constraints.append((a, b))
    return (w for w in weak_orders if all(w[a] < w[b] for a, b in constraints))


def classification(points):
    """0 incomparable, 1 cyclic, 2 chronologically orderable."""
    predecessors = [set() for p in points]
    for i, j in combinations(range(len(points)), 2):
        differences = tuple(a - b for a, b in zip(points[i], points[j]))
        if sum(d < 0 for d in differences) >= 2:
            predecessors[j].add(i)
        elif sum(d > 0 for d in differences) >= 2:
            predecessors[i].add(j)
        else:
            return 0
    remaining = set(range(len(points)))
    while remaining:
        starts = {i for i in remaining if not predecessors[i] & remaining}
        if not starts:
            return 1
        remaining -= starts
    return 2


def valid_balls():
    counts = Counter()
    accepted = []
    for labels in product(range(1, 6), repeat=9):
        x, a, b, c, d, ac, bc, ca, da = labels
        if not (a < b and c < d and len({x, a, b, c, d}) == 5
                and ac in (c, d) and bc in (c, d)
                and ca in (a, b) and da in (a, b)):
            continue
        rows = tuple(compatible_orders(labels, 0))
        cols = tuple(compatible_orders(labels, 1))
        for y, z in product(rows, cols):
            points = tuple((label, y[i], z[j])
                           for label, (i, j) in zip(labels, incidence))
            outcome = classification(points)
            counts[outcome] += 1
            if outcome == 2:
                accepted.append((y, z, points))
    return counts, accepted


def main():
    counts, accepted = valid_balls()
    print("Weak rank assignment counts", dict(sorted(counts.items())))
    assert len(accepted) == 2
    for y, z, points in accepted:
        assert len(set(y)) == len(set(z)) == 5
        assert points[0][0] == 3
        points = tuple((x, 2 * yy, 2 * zz) for x, yy, zz in points)
        for axis, outer in ((1, y[3:]), (2, z[3:])):
            for rank in outer:
                allowed = set()
                for label, t in product(range(1, 6), range(-1, 10)):
                    point = ((label, 2 * rank, t) if axis == 1
                             else (label, t, 2 * rank))
                    if point not in points and classification((*points, point)) == 2:
                        allowed.add((label, t))
                print("Outer endpoint", axis, rank, sorted(allowed))
                assert len(allowed) == 1


    local_relaxation = ((2, 0, 2), (1, 0, 0), (4, 0, 3),
                        (3, 2, 2), (5, 3, 2), (3, 1, 0),
                        (5, 4, 3), (4, 2, 4), (1, 3, 1))
    minima = [min(sum(len(set(axis)) for axis in zip(*subset))
                  for subset in combinations(local_relaxation, k))
              for k in range(1, 7)]
    assert classification(local_relaxation) == 1
    assert minima == [3, 5, 7, 8, 10, 11]
    print("Off-center cyclic profile support minima", minima)


if __name__ == "__main__":
    main()
