"""Exhaust finite width-five 2-core neighborhoods having specified branch path lengths."""

from collections import Counter
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

from branch_stars import encode, SOLVER


def partitions_of_endpoints(lengths, groups=(), arm=0):
    if arm == len(lengths):
        yield groups
        return
    for index, group in enumerate(groups):
        if lengths[group[0]] % 2 == lengths[arm] % 2:
            yield from partitions_of_endpoints(
                lengths, groups[:index] + (group + (arm,),) + groups[index + 1:], arm + 1
            )
    yield from partitions_of_endpoints(lengths, groups + ((arm,),), arm + 1)


def first_neighborhood(lengths, group):
    sides = (0,) + tuple(lengths[g[0]] % 2 for g in group)
    edges = set()
    for end, arms in enumerate(group, start=1):
        for arm in arms:
            tail = 0
            for _ in range(lengths[arm] - 1):
                head = len(sides)
                sides += (1 - sides[tail],)
                edges.add(tuple(sorted((head, tail))))
                tail = head
            edge = tuple(sorted((end, tail)))
            if edge in edges:
                return
            edges.add(edge)
    yield from complete_peripheral_branches(sides, edges, len(group), len(sides))


def complete_peripheral_branches(sides, edges, last_branch, boundary_start):
    degree = Counter(p for edge in edges for p in edge)
    x = next((p for p in range(1, last_branch + 1) if degree[p] < 3), None)
    if x is None:
        yield from complete_boundary(sides, edges, boundary_start, len(sides))
        return
    for y in range(1, len(sides) + 1):
        if y < len(sides):
            if sides[x] == sides[y] or degree[y] >= 3:
                continue
            if last_branch < y < boundary_start:
                continue
            new_sides = sides
        else:
            new_sides = sides + (1 - sides[x],)
        e = tuple(sorted((x, y)))
        if e not in edges:
            yield from complete_peripheral_branches(new_sides, edges | {e}, last_branch, boundary_start)


def complete_boundary(sides, edges, boundary_start, boundary_stop):
    degree = Counter(p for edge in edges for p in edge)
    x = next((p for p in range(boundary_start, boundary_stop)
              if degree[p] == 1), None)
    if x is None:
        yield tuple(sorted(edges))
        return
    for y in range(1, len(sides) + 1):
        if y < len(sides):
            if sides[x] == sides[y] or degree[y] != 1:
                continue
            if not boundary_start <= y < boundary_stop:
                continue
            new_sides = sides
        else:
            new_sides = sides + (1 - sides[x],)
        e = tuple(sorted((x, y)))
        if e not in edges:
            yield from complete_boundary(new_sides, edges | {e}, boundary_start, boundary_stop)


def patterns(lengths):
    graphs = {
        graph
        for group in partitions_of_endpoints(lengths)
        for graph in first_neighborhood(lengths, group)
    }
    return sorted(graphs, key=lambda graph: (len(graph), graph))


def check_graph(edges, work_directory, proof_directory=None):
    ranks = {vertex: index for index, vertex in enumerate(sorted({v for e in edges for v in e}))}
    formula, decode, _, _, _ = encode([(ranks[a], ranks[b]) for a, b in edges])
    path = work_directory / 'query.cnf'
    path.write_text(formula.dimacs())
    args = [str(SOLVER), '-q', '-t', '3']
    if proof_directory is not None:
        args += ['--plain', '--lrat', '--no-binary']
    args.append(str(path))
    if proof_directory is not None:
        args.append(str(proof_directory / 'proof.lrat'))
    check = subprocess.run(args, text=True, capture_output=True, timeout=6)
    status = {0: 'unknown', 10: 'SAT', 20: 'UNSAT'}[check.returncode]
    result = {'edges': edges, 'status': status}
    if status == 'SAT':
        model = {int(value) for line in check.stdout.splitlines() if line.startswith('v ')
                 for value in line[2:].split()}
        assert all(any(lit in model for lit in clause) for clause in formula.clauses)
        result['witness'] = decode(model)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lengths', nargs=3, type=int)
    parser.add_argument('--stop-after-witness', action='store_true')
    args = parser.parse_args()
    counts = Counter()
    candidates = patterns(args.lengths)
    with tempfile.TemporaryDirectory(prefix='gowers-five-local-') as temp:
        for shape in candidates:
            result = check_graph(shape, Path(temp))
            counts[result['status']] += 1
            if result['status'] != 'UNSAT':
                print(json.dumps(result), flush=True)
            if result['status'] == 'SAT' and args.stop_after_witness:
                break
    print(json.dumps({'lengths': args.lengths, 'patterns': len(candidates), 'counts': counts}))


if __name__ == '__main__':
    main()
