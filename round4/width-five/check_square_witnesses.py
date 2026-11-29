"""Verify the square witnesses extending the certified finite width-five range."""

from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]


def append(first, second, offset):
    return first + [(x, y + offset, z + offset) for x, y, z in second]


def checked_square(n, points):
    expected = 1 if n == 1 else (24 * n) // 11
    if len(points) != expected:
        raise ValueError(f'Incorrect size at n={n}')
    if not all(1 <= x <= 5 and 1 <= y <= n and 1 <= z <= n for x, y, z in points):
        raise ValueError(f'Incorrect ranks at n={n}')
    for p, q in combinations(points, 2):
        if sum(a < b for a, b in zip(p, q)) < 2:
            raise ValueError(f'Chronology failed at n={n}: {p}, {q}')
    print(n, expected)


def main():
    small_log = ROOT / 'round2' / 'width5-initial.jsonl'
    initial = [json.loads(line) for line in small_log.read_text().splitlines() if line]
    checked_square(0, [])
    for record in initial:
        checked_square(record['n'], record['points'])
    theta_log = ROOT / 'round3' / 'wider' / 'theta-through19.jsonl'
    theta_records = [json.loads(line) for line in theta_log.read_text().splitlines() if line]
    def witness(lengths):
        return next(record['witness'] for record in theta_records if record['parameters'] == lengths)
    first = witness([4, 4, 4])
    block11 = first + [(x, z + 5, y + 6) for x, y, z in first]
    block6 = witness([3, 5, 5])
    block2 = [(1, 1, 1), (2, 1, 2), (3, 2, 1), (4, 2, 2)]
    checked_square(11, block11)
    checked_square(12, append(block6, block6, 6))
    checked_square(13, append(block11, block2, 11))
    checked_square(17, append(block11, block6, 11))


if __name__ == '__main__':
    main()
