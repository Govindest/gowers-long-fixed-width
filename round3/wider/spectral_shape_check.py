"""Enumerate width-four chronological label and rank assignments on five trees."""

from itertools import combinations, permutations


SHAPES = (
    ("T(2,2,3)", 0, (2, 2, 3)),
    ("T(1,3,4)", 0, (1, 3, 4)),
    ("T(1,2,6)", 0, (1, 2, 6)),
    ("D(3)+", 3, (1, 2)),
    ("D(4)+", 4, (1, 2)),
)


def incidence(distance, arms):
    edges = []
    parity = [0]

    def path(start, length):
        for _ in range(length):
            end = len(parity)
            parity.append(1 - parity[start])
            edges.append((start, end) if parity[start] == 0 else (end, start))
            start = end
        return start

    other = path(0, distance)
    for arm in arms:
        path(0, arm)
    if distance:
        for _ in range(2):
            path(other, 1)

    rows = {v: i for i, v in enumerate(v for v, p in enumerate(parity) if p == 0)}
    cols = {v: i for i, v in enumerate(v for v, p in enumerate(parity) if p == 1)}
    return [(rows[y], cols[z]) for y, z in edges], len(rows), len(cols)


def orderings(prerequisites):
    ranks = [0] * len(prerequisites)

    def search(mask, rank):
        if rank == len(ranks):
            yield tuple(ranks)
        else:
            for node, required in enumerate(prerequisites):
                if not (mask >> node & 1 or required & ~mask):
                    ranks[node] = rank
                    yield from search(mask | (1 << node), rank + 1)

    yield from search(0, 0)


def check_shape(distance, arms, word=None):
    edges, rows, cols = incidence(distance, arms)
    pairs = list(combinations(range(len(edges)), 2))
    edge_set = set(edges)
    conflicts = [[] for _ in edges]
    for i, j in pairs:
        a, b = edges[i]
        c, d = edges[j]
        if (a, d) in edge_set or (c, b) in edge_set:
            conflicts[j].append(i)

    labels = [0] * len(edges)
    counts = dict(labelings=0, ranked=0, cyclic=0, chronological=0)

    def labelings(index):
        if index == len(edges):
            yield tuple(labels)
            return
        used = {labels[i] for i in conflicts[index]}
        for label in range(4):
            if label not in used:
                labels[index] = label
                yield from labelings(index + 1)

    assignments = labelings(0) if word is None else (
        tuple(rank[label] for label in word) for rank in permutations(range(4))
    )
    for x in assignments:
        counts["labelings"] += 1
        row_requirements, col_requirements = [0] * rows, [0] * cols
        same_label = []
        for i, j in pairs:
            if x[i] == x[j]:
                same_label.append((i, j))
                continue
            lo, hi = (i, j) if x[i] < x[j] else (j, i)
            a, b = edges[lo]
            c, d = edges[hi]
            if a == c:
                col_requirements[d] |= 1 << b
            if b == d:
                row_requirements[c] |= 1 << a

        for row_rank in orderings(row_requirements):
            requirements = col_requirements.copy()
            for i, j in same_label:
                a, b = edges[i]
                c, d = edges[j]
                if row_rank[a] < row_rank[c]:
                    requirements[d] |= 1 << b
                else:
                    requirements[b] |= 1 << d
            y = [row_rank[a] for a, _ in edges]
            for col_rank in orderings(requirements):
                counts["ranked"] += 1
                z = [col_rank[b] for _, b in edges]
                indeg = [0] * len(edges)
                for i, j in pairs:
                    before = (x[i] < x[j]) + (y[i] < y[j]) + (z[i] < z[j])
                    if before >= 2:
                        indeg[j] += 1
                    else:
                        assert (x[j] < x[i]) + (y[j] < y[i]) + (z[j] < z[i]) >= 2
                        indeg[i] += 1
                if len(set(indeg)) == len(edges):
                    counts["chronological"] += 1
                    print("Witness:", sorted(zip(indeg, x, y, z)), flush=True)
                else:
                    counts["cyclic"] += 1
    return counts


if __name__ == "__main__":
    for name, distance, arms in SHAPES:
        print(name, check_shape(distance, arms), flush=True)

    print("Weighted path prefix", check_shape(0, (7,), (0, 1, 2, 0, 3, 1, 0)))
