"""Test cheap branch profiles that could defeat a stronger density bound."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import tempfile

from core_neighborhoods import check_graph, complete_boundary, complete_peripheral_branches


def loops(stem_length):
    sides = (0, stem_length % 2)
    edges = set()
    tail = 0
    for _ in range(stem_length - 1):
        new = len(sides)
        sides += (1 - sides[tail],)
        edges.add(tuple(sorted((new, tail))))
        tail = new
    edges.add(tuple(sorted((tail, 1))))
    tail = 0
    for _ in range(3):
        new = len(sides)
        sides += (1 - sides[tail],)
        edges.add(tuple(sorted((new, tail))))
        tail = new
    edges.add((0, tail))
    yield from complete_peripheral_branches(sides, edges, 1, len(sides))


def double333():
    # Shared path uses A=0, B=1. All other peripheral branches have distinct
    # ends within each star. Same-side peripheral attachments would already
    # be excluded by the individual (3,3,3) completion table.
    sides = (0, 1, 1, 1, 0, 0)
    edges = set()
    for x, y in ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5)):
        q = len(sides)
        sides += (1 - sides[x], sides[x])
        edges.update((tuple(sorted((x, q))), (q, q + 1), tuple(sorted((y, q + 1)))))
    for count in range(3):
        for links in combinations(((2, 4), (2, 5), (3, 4), (3, 5)), count):
            if len({p for edge in links for p in edge}) != 2 * count:
                continue
            linked_sides = sides
            linked_edges = edges | set(links)
            degree = Counter(v for e in linked_edges for v in e)
            for x in range(2, 6):
                for _ in range(3 - degree[x]):
                    linked_edges.add((x, len(linked_sides)))
                    linked_sides += (1 - linked_sides[x],)
            yield from complete_boundary(linked_sides, linked_edges, len(sides), len(linked_sides))


def main():
    all_sources = {f'loop4_with_stem{length}': set(loops(length)) for length in (1, 2, 3)}
    all_sources['adjacent_low_333'] = set(double333())
    with tempfile.TemporaryDirectory(prefix='gowers-five-double-') as temp:
        for source, forms in all_sources.items():
            res = Counter()
            for graph in sorted(forms, key=lambda g: (len(g), g)):
                verdict = check_graph(graph, Path(temp))
                res[verdict['status']] += 1
                if verdict['status'] != 'UNSAT':
                    print(json.dumps({'source': source, **verdict}), flush=True)
                    if verdict['status'] == 'SAT':
                        break
            print(json.dumps({'source': source, 'patterns': len(forms), 'checked': res}), flush=True)


if __name__ == '__main__':
    main()
