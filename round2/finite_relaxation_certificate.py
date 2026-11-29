from math import comb, factorial
from itertools import combinations

word = (1, 2, 3, 1, 4, 2, 1, 3, 2, 4)
seed = [(label, ((i + 1) // 2) % 5 + 1, i // 2 + 1) for i, label in enumerate(word)]
minima = [min(sum(len({edge[axis] for edge in subset}) for axis in range(3))
              for subset in combinations(seed, k)) for k in range(1, 6)]
assert minima == [3, 5, 7, 8, 10]
t = 90
A = factorial(10*t)//(factorial(3*t)**2 * factorial(2*t)**2)
B = factorial(10*t)//factorial(2*t)**5
M = factorial(10*t)//factorial(t)**10
assert comb(2*t,t)**10 > A
assert M*M > A*B*B
print("Seed and length-900 type-class certificate verified.")

comparable_cycle = [
    (1,1,1), (2,1,3), (4,2,3), (1,2,2), (3,5,2),
    (4,5,5), (2,3,5), (1,3,4), (4,4,4), (3,4,1),
]
def less_two(a, b):
    return sum(x < y for x, y in zip(a, b)) >= 2

assert all(less_two(a, b) or less_two(b, a) for a, b in combinations(comparable_cycle, 2))
a, b, c = (1,3,4), (3,4,1), (4,2,3)
assert less_two(a, b) and less_two(b, c) and less_two(c, a)
assert [min(sum(len({edge[axis] for edge in subset}) for axis in range(3))
            for subset in combinations(comparable_cycle, k)) for k in range(1, 7)] == [3, 5, 7, 8, 10, 11]
print("Comparable seed has the same type counts and all local exclusions, plus a directed triangle.")
