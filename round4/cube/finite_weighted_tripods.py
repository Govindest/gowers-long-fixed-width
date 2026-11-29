"""Exact weighted width-four norm certificates for bounded tripods."""

from collections import defaultdict
from functools import cache
from itertools import combinations

from path_language import realizations

ARMS = [(1,2,n) for n in range(2,6)] + [(1,3,3),(2,2,2)]
ZERO = (0,0,0,0)


def tripod(lengths):
    graph = []
    even, odd = {0:0}, {}
    vertices = 1
    for length in lengths:
        current = 0
        for step in range(length):
            if step % 2:
                even[vertices] = len(even)
            else:
                odd[vertices] = len(odd)
            graph.append((current,vertices))
            current = vertices
            vertices += 1
    incidence = [(even[u],odd[v]) if u in even else (even[v],odd[u]) for u,v in graph]
    return graph, incidence, vertices


def chronological_labelings(incidence):
    positions = set(incidence)
    conflicts = [[] for _ in incidence]
    for i,j in combinations(range(len(incidence)),2):
        r,c = incidence[i]
        y,z = incidence[j]
        if (r,z) in positions or (y,c) in positions:
            conflicts[j].append(i)

    def fill(word):
        if len(word) == len(incidence):
            if next(realizations(word,incidence),None) is not None:
                yield word
            return
        forbidden = {word[i] for i in conflicts[len(word)]}
        for label in range(4):
            if label not in forbidden:
                yield from fill(word+(label,))

    return tuple(fill(()))


def shift(exp, c):
    return exp[:c]+(exp[c]+1,)+exp[c+1:]


@cache
def power_of_sum(n):
    """Coefficients of (x0+x1+x2+x3)^n."""
    if n == 0:
        return {ZERO:1}
    result = defaultdict(int)
    for exp, coefficient in power_of_sum(n-1).items():
        for color in range(4):
            result[shift(exp,color)] += coefficient
    return result


def matching_determinant(edges,n):
    """Determinant of sqrt(S)I-W, divided by sqrt(S) if n is odd.

    A determinant term from an acyclic support can only have fixed points
    and transpositions. The latter are pairwise disjoint edges.
    """
    coefficients = defaultdict(int)
    def visit(i, used, counts, size):
        if i == len(edges):
            sign = (-1)**size
            for exp, val in power_of_sum(n//2-size).items():
                coefficients[tuple(a+b for a,b in zip(counts,exp))] += sign*val
            return
        u,v,c = edges[i]
        bits = (1<<u)|(1<<v)
        visit(i+1,used,counts,size)
        if used & bits == 0:
            visit(i+1,used|bits,shift(counts,c),size+1)

    visit(0,0,ZERO,0)
    return min(coefficients.values(),default=0)


def verify():
    checks = 0
    for arms in ARMS:
        graph,incidence,n = tripod(arms)
        words = chronological_labelings(incidence)
        count = 0
        for word in words:
            edges = tuple((u,v,w) for (u,v),w in zip(graph,word))
            for vertices in range(1,1<<n):
                sub = tuple((u,v,w) for u,v,w in edges
                            if (vertices>>u)&1 and (vertices>>v)&1)
                coefficient = matching_determinant(sub,vertices.bit_count())
                assert coefficient>=0, (arms,word,vertices,coefficient)
                count += 1
        checks += count
        print(arms, len(words), count)
    print('All principal-minor coefficient checks',checks)


if __name__=='__main__':
    verify()
