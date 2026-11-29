"""Exhaust a full 2-core neighborhood with three distinct (2,2,2) branch paths."""

from collections import Counter
from itertools import pairwise
import json
from branch_stars import probe
import branch_stars


def partitions(groups=(), index=0):
    """Partition six labeled ports, without joining ports of the same branch."""
    if index == 6:
        yield groups
    else:
        for i, group in enumerate(groups):
            if all(p // 2 != index // 2 for p in group):
                yield from partitions(groups[:i] + (group + (index,),) + groups[i + 1:],
                                      index + 1)
        yield from partitions(groups + ((index,),), index + 1)


def shape(groups):
    # Branch 0 meets branch i through degree-two column i+3 (i=1,2,3).
    first = [(v, i + 3) for i in range(1, 4) for v in (0, i)]
    extra_vertex = 7 + len(groups)
    for i, group in enumerate(groups, start=7):
        first.extend((p // 2 + 1, i) for p in group)
        if len(group) == 1:
            first.append((extra_vertex, i))
            extra_vertex += 1
    return first


def main():
    results = Counter()
    for groups in partitions():
        branch_stars.star = lambda _, groups=groups: shape(groups)
        result = probe((2, 2, 2))
        results[result['status']] += 1
        print(json.dumps({'groups': groups, **result}), flush=True)
    print(dict(results))


if __name__ == '__main__':
    main()
