"""Find density improvements with two or three independent cycles."""

from collections import Counter
from itertools import permutations
from pathlib import Path
import argparse
import json
import tempfile

from branch_stars import SOLVER
from core_neighborhoods import check_graph
from verify_discharging import verify_family
from tricyclic import all_kernels, compose, shape


def candidates(kernel, total):
    vertices = max(v for e in kernel for v in e) + 1
    for lengths in compose(total, [4 if a == b else 1 for a,b in kernel]):
        direct = [edge for edge, length in zip(kernel,lengths) if length == 1]
        if len(set(direct)) != len(direct):
            continue
        incident = [[] for _ in range(vertices)]
        for (a,b),length in zip(kernel,lengths):
            incident[a].append(length)
            incident[b].append(length)
        sums = list(map(sum,incident))
        if min(sums) < 9:
            continue
        if any(n == 9 and ports != [3,3,3] for ports,n in zip(incident,sums)):
            continue
        if any(min(sums[a],sums[b]) == 9 and max(sums[a],sums[b]) <= 10 for a,b in kernel):
            continue
        if any(s == 9 and len({b if a == j else a for a,b in kernel if j in (a,b)}) != 3
               for j,s in enumerate(sums)):
            continue
        if any(tuple(sorted(ports)) in {(1,3,6),(2,3,5)} for ports in incident):
            continue
        equivalent = []
        for perm in permutations(range(vertices)):
            pairs = sorted((tuple(sorted((perm[a],perm[b]))),length) for (a,b),length in zip(kernel,lengths))
            if tuple(pair for pair,length in pairs) == kernel:
                equivalent.append(tuple(length for pair,length in pairs))
        if lengths == min(equivalent):
            yield lengths


def bipartite(edges):
    neighbors = {}
    for a,b in edges:
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    sides = {0: 0}
    active = [0]
    while active:
        a = active.pop()
        for b in neighbors[a]:
            if b in sides:
                if sides[b] == sides[a]:
                    return False
            else:
                sides[b] = 1 - sides[a]
                active.append(b)
    return len(sides) == len(neighbors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true')
    parser.add_argument('--solver', type=Path, default=SOLVER)
    args = parser.parse_args()
    two = [((0,1),(0,1),(0,1)),((0,0),(0,1),(1,1))]
    four = sorted(set(all_kernels()))
    families = [(2,two,9,11),(4,four,20,23)]
    with tempfile.TemporaryDirectory(prefix='width-five-bounded-kernels-') as work:
        for size, kernels, lower, upper in families:
            for m in range(lower,upper + 1):
                graphs = []
                counts = Counter()
                for k in kernels:
                    for lengths in candidates(k,m):
                        edges = tuple(sorted(tuple(sorted(edge)) for edge in shape(k,lengths)))
                        if not bipartite(edges):
                            counts['non-bipartite'] += 1
                            continue
                        if args.proofs:
                            ranks = {v: i for i, v in enumerate(sorted({u for e in edges for u in e}))}
                            graphs.append(tuple((ranks[a],ranks[b]) for a,b in edges))
                            continue
                        record = check_graph(edges,Path(work))
                        counts[record['status']] += 1
                        if record['status'] != 'UNSAT':
                            print(json.dumps({'kernel':k,'lengths':lengths,'count':m,**record}),flush=True)
                        if record['status'] == 'SAT':
                            return
                if args.proofs:
                    verify_family((size,m),graphs,args.solver,Path(work))
                else:
                    print(json.dumps({'branches':size,'edges':m,'counts':counts}),flush=True)


if __name__ == '__main__':
    main()
