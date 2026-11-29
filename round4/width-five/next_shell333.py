"""One more 2-core shell at the sole surviving (3,3,3) neighborhood."""

from collections import Counter
from pathlib import Path
import json
import tempfile

from core_neighborhoods import check_graph

HERE = Path(__file__).resolve().parent


def partitions(items, blocks=()):
    if not items:
        yield blocks
        return
    first, *rest = items
    for i, block in enumerate(blocks):
        yield from partitions(rest, blocks[:i] + (block + (first,),) + blocks[i+1:])
    yield from partitions(rest, blocks + ((first,),))


def main():
    record = json.loads((HERE / 'core-neighborhood-333.jsonl').read_text().splitlines()[0])
    edges = [tuple(e) for e in record['edges']]
    degree = Counter(v for e in edges for v in e)
    leaves = [v for v, d in sorted(degree.items()) if d == 1]
    kept = [e for e in edges if all(v not in leaves for v in e)]
    mates = {u: v for a, b in edges for u, v in ((a, b), (b, a)) if u in leaves}
    assert len(leaves) == 6
    result = Counter()
    with tempfile.TemporaryDirectory(prefix='gowers-five-next-shell-') as temp:
        for groups in partitions(leaves):
            if any(len(g) > 3 for g in groups):
                continue
            current = kept.copy()
            fresh_tip = max(degree) + 1
            for g in groups:
                root = min(g)
                current += [(mates[x], root) for x in g]
                if len(g) == 1:
                    current.append((root, fresh_tip))
                    fresh_tip += 1
            verdict = check_graph(current, Path(temp))
            result[verdict['status']] += 1
            if verdict['status'] != 'UNSAT':
                print(json.dumps({'groups': groups, **verdict}), flush=True)
    print(dict(result), flush=True)


if __name__ == '__main__':
    main()
