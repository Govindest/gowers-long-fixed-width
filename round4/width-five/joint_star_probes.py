"""Test a few explicit joint neighborhoods at branch sums nine through eleven."""

from collections import Counter
from pathlib import Path
import json
import tempfile

from core_neighborhoods import check_graph


def fresh_arms(paths, branch_vertices):
    """Make specified paths, complete branch degrees and extend each open port."""
    edges = set()
    count = branch_vertices
    for a, b, length in paths:
        path = (a, *range(count, count + length - 1), b)
        count += length - 1
        edges.update(tuple(sorted(pair)) for pair in zip(path, path[1:]))
    degree = Counter(v for e in edges for v in e)
    for v in range(branch_vertices):
        if degree[v] > 3:
            raise ValueError('invalid branch degree')
        for _ in range(3 - degree[v]):
            edges.add((v, count))
            edges.add((count, count + 1))
            count += 2
    return tuple(sorted(edges))


def main():
    forms = [
        ('333/335 distinct arms', [(0,1,3),(0,2,3),(0,3,3),(1,4,3),(1,5,5)], 6),
        ('333/335 parallel arms', [(0,1,3),(0,2,3),(0,3,3),(1,4,3),(1,4,5)], 5),
        ('333/344 distinct arms', [(0,1,3),(0,2,3),(0,3,3),(1,4,4),(1,5,4)], 6),
        ('333/344 one common terminal', [(0,1,3),(0,2,3),(0,3,3),(1,2,4),(1,4,4)], 5),
        ('333/344 two common terminals', [(0,1,3),(0,2,3),(0,3,3),(1,2,4),(1,3,4)], 4),
        ('333/loop4 and stem3', [(0,1,3),(0,2,3),(0,3,3),(1,1,4)], 4),
    ]
    with tempfile.TemporaryDirectory(prefix='gowers-five-joint-probes-') as work:
        for label, paths, vertices in forms:
            shape = fresh_arms(paths, vertices)
            print(json.dumps({'type': label, **check_graph(shape, Path(work))}), flush=True)


if __name__ == '__main__':
    main()
