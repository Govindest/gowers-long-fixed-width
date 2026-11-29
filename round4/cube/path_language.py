"""Exact chronology test for a width-four path with specified ordered labels.

Rank enumeration is adapted from round3/wider/spectral_shape_check.py.
Every pair of path edges shares at most one projected coordinate.
The filters implement strict ordering on the two non-tied coordinates.
"""

from itertools import combinations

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


def realizations(x, edges=None, row_requirements=None, col_requirements=None):
    if edges is None:
        edges = [(i//2, (i+1)//2) for i in range(len(x))]
    rows, cols = 1 + max(y for y,z in edges), 1 + max(z for y,z in edges)
    pairs = list(combinations(range(len(edges)), 2))
    row_requirements = [0] * rows if row_requirements is None else row_requirements.copy()
    col_requirements = [0] * cols if col_requirements is None else col_requirements.copy()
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
                yield tuple(y), tuple(z)



def check_word(word):
    return next(realizations(word), None) is not None


def extend(language):
    return {
        prefix + (color,)
        for prefix in language
        for color in range(4)
        if color not in prefix[-2:]
        and prefix[1:] + (color,) in language
        and check_word(prefix + (color,))
    }


def recurrent_components(language):
    from collections import defaultdict
    forward, backward = defaultdict(set), defaultdict(set)
    vertices = set()
    for word in language:
        prefix, suffix = word[:-1], word[1:]
        forward[prefix].add(suffix)
        backward[suffix].add(prefix)
        vertices.update((prefix,suffix))

    def reach(source, graph):
        found = {source}
        stack = [source]
        while stack:
            tail = stack.pop()
            for head in graph[tail] - found:
                found.add(head)
                stack.append(head)
        return found

    while vertices:
        source = min(vertices)
        component = reach(source,forward) & reach(source,backward)
        vertices -= component
        if len(component) > 1 or source in forward[source]:
            yield component, forward


def balanced(component, forward):
    bases = {(color,): tuple(4*int(color==i)-1 for i in range(4)) for color in range(4)}
    base = min(component)
    potential = {base: (0,0,0,0)}
    stack = [base]
    while stack:
        u = stack.pop()
        for v in forward[u] & component:
            p = tuple(a+b for a,b in zip(potential[u], bases[v[-1:]]))
            if v not in potential:
                potential[v] = p
                stack.append(v)
            elif p != potential[v]:
                return False
    return True


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("length", type=int)
    args = parser.parse_args()
    language = {(i,) for i in range(4)}
    for width in range(2,args.length+1):
        language = extend(language)
        components = sorted((len(s),balanced(s,f)) for s,f in recurrent_components(language))
        print(width, len(language), components, flush=True)
