#!/usr/bin/env python3
"""Reproduce the exact counterexamples to two corner-grid partitions."""

from collections import defaultdict
from itertools import combinations, product


def corner_graph(sequence, axis):
    for a, b in combinations(sequence, 2):
        assert sum(x < y for x, y in zip(a, b)) >= 2, (a, b)
    groups = defaultdict(list)
    for point in sequence:
        groups[point[axis]].append((point[(axis + 1) % 3], point[(axis + 2) % 3]))
    occupied = {cell for group in groups.values() for cell in group}
    edges = defaultdict(set)
    for group in groups.values():
        for (y, z), (y_next, z_next) in combinations(group, 2):
            assert y < y_next and z < z_next
            u, v = (y, z_next), (y_next, z)
            assert not occupied.intersection((u, v))
            edges[u].add(v)
            edges[v].add(u)
    return edges, occupied


def grid(cells):
    return set(product({y for y, _ in cells}, {z for _, z in cells}))


def check_examples():
    sequence = [
        (1, 2, 1), (3, 3, 1), (1, 4, 2), (2, 5, 2),
        (4, 2, 3), (4, 3, 4), (5, 4, 3), (5, 5, 4),
    ]
    edges, _ = corner_graph(sequence, axis=1)
    star1, star2 = edges[(2, 5)], edges[(1, 4)]
    assert star1 == {(3, 1), (4, 2)}
    assert star2 == {(3, 1), (4, 3)}
    assert (4, 1) in grid(star1) & grid(star2)
    assert (4, 1) not in star1 | star2

    sequence = [
        (1, 1, 1), (1, 2, 2), (2, 4, 2), (3, 1, 5), (4, 2, 4), (4, 4, 5),
    ]
    edges, _ = corner_graph(sequence, axis=1)
    assert edges[(1, 3)] == {(5, 1)}
    assert edges[(5, 1)] == {(1, 3)}
    assert edges[(2, 4)] == {(4, 1), (5, 2)}
    assert (5, 1) in grid(edges[(2, 4)])

    sequence = [
        (2, 1, 1), (3, 1, 2), (1, 2, 3), (1, 3, 4), (2, 3, 6),
        (3, 4, 3), (4, 5, 1), (6, 4, 4), (6, 5, 6),
    ]
    edges, occupied = corner_graph(sequence, axis=2)
    path = [(4, 1), (2, 5), (6, 3), (1, 4), (3, 2)]
    for i, cell in enumerate(path):
        neighbors = [neighbor for j, neighbor in enumerate(path) if abs(i-j) == 1]
        assert edges[cell] == set(neighbors)
    assert (3, 1) in occupied & grid(path[::2])


if __name__ == "__main__":
    check_examples()
    print("All three counterexamples verified.")
