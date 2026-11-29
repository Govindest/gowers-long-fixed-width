"""Independent enumeration and leaf recurrence for the weighted tripod table."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from finite_weighted_tripods import ARMS, tripod
from verify_transfer import chronological


def direct_labels(incidence):
    rows = 1 + max(y for y, z in incidence)
    cols = 1 + max(z for y, z in incidence)
    s = set(incidence)
    pairs = list(combinations(range(len(s)), 2))
    blocked = [(i, j) for i, j in pairs if
               ((incidence[i][0], incidence[j][1]) in s or
                (incidence[j][0], incidence[i][1]) in s)]
    for labels in product(range(4), repeat=len(s)):
        if any(labels[i] == labels[j] for i,j in blocked):
            continue
        for y, z in product(permutations(range(rows)), permutations(range(cols))):
            points = tuple((x, y[r], z[c]) for x, (r, c) in zip(labels, incidence))
            if any(any(a == b for a,b in zip(points[i],points[j])) and
                   abs(sum((a < b) - (a > b) for a,b in zip(points[i],points[j]))) != 2
                   for i,j in pairs):
                continue
            if chronological(points):
                yield labels
                break


def verify_recurrence(graph, order, labels):
    incidence = [dict() for _ in range(order)]
    for (u,v),c in zip(graph,labels):
        incidence[u][v] = c
        incidence[v][u] = c

    @cache
    def determinant(vertices):
        # Build the coefficient polynomial after removing one factor of
        # lambda in odd order and substituting lambda²=sum(x0..x3).
        if not vertices:
            return Counter({(0,0,0,0):1})
        for u in vertices:
            neighbors = vertices & incidence[u].keys()
            if len(neighbors) <= 1:
                break
        else:
            raise AssertionError("expected a forest")
        term = determinant(vertices - {u})
        if len(vertices) % 2 == 0:
            result = Counter()
            for color in range(4):
                bump(result,term,color,1)
        else:
            result = term.copy()
        if neighbors:
            v = next(iter(neighbors))
            bump(result,determinant(vertices - {u,v}),incidence[u][v],-1)
        return result

    for mask in range(1,1<<order):
        polynomial = determinant(frozenset(i for i in range(order) if mask>>i&1))
        assert all(value >= 0 for value in polynomial.values())


def bump(result, term, color, sign):
    for exp,value in term.items():
        result[exp[:color]+(exp[color]+1,)+exp[color+1:]] += sign*value


if __name__=='__main__':
    for arms,expected in zip(ARMS,(16,8,0,0,8,12)):
        graph,incidence,n=tripod(arms)
        words=tuple(direct_labels(incidence))
        assert len(words)==expected,(arms,expected,words)
        for labels in words:
            verify_recurrence(graph,n,labels)
        print(arms,expected,"independently verified",flush=True)
