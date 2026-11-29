"""Verify the finite-state certificate by direct rank permutations and acyclicity."""

import json
from itertools import combinations, permutations, product
from pathlib import Path


def chronological(points):
    n = len(points)
    incoming = [0] * n
    outgoing = [0] * n
    for i, j in combinations(range(n), 2):
        signs = tuple((a > b) - (a < b) for a, b in zip(points[i], points[j]))
        if signs.count(-1) >= 2:
            src, dst = i, j
        elif signs.count(1) >= 2:
            src, dst = j, i
        else:
            return False
        incoming[dst] += 1
        outgoing[src] |= 1 << dst
    free = [v for v, degree in enumerate(incoming) if degree == 0]
    removed = 0
    while free:
        v = free.pop()
        removed += 1
        for dst in range(n):
            if outgoing[v] & (1 << dst):
                incoming[dst] -= 1
                if incoming[dst] == 0:
                    free.append(dst)
    return removed == n


def realization_set(labels):
    n = len(labels)
    rows = tuple(permutations(range((n + 1) // 2)))
    cols = tuple(permutations(range(n // 2 + 1)))
    points = (tuple((color, y[i // 2], z[(i + 1) // 2]) for i, color in enumerate(labels))
              for y, z in product(rows, cols))
    return {p for p in points if chronological(p)}


def project(points):
    x, y, z = zip(*points)
    rows = sorted(set(y))
    cols = sorted(set(z))
    return tuple((a, rows.index(b), cols.index(c)) for a, b, c in points)


def changes(state, phase, next_label):
    axis = 2 if phase % 2 == 1 else 1
    points = tuple((x, 2 * y, 2 * z) for x, y, z in state)
    for strict_middle in range(-1, max(p[axis] for p in points) + 2, 2):
        new = list(points[-1])
        new[0] = next_label
        new[axis] = strict_middle
        after = points + (tuple(new),)
        if chronological(after):
            yield project(after[:4] + after[5:])


def verify():
    cert = json.loads(Path(__file__).with_name("TRANSFER_CERT.json").read_text())
    assert len(cert) == 24
    assert {tuple(item["labels"]) for item in cert} == set(permutations(range(4)))
    for item in cert:
        a, b, c, d = item["labels"]

        def label(i):
            reference = (a, b, c, a, d, b, c, a)
            return reference[i] if i < 8 else (d, b, c, a)[(i - 8) % 4]

        for n in (5, 7):
            assert not realization_set(tuple(map(label, range(n-1))) + (label(n-4),))
        history = [{tuple(tuple(p) for p in state) for state in stage}
                   for stage in item["sets"]]
        initial = realization_set(tuple(map(label, range(8))))
        if not history:
            assert not initial and item["return"] is None
            continue
        assert history[0] == initial
        for index, states in enumerate(history):
            phase = index + 8
            if phase % 2 == 0:
                assert not any(any(changes(s, phase, label(phase - 3))) for s in states)
            following = {u for s in states for u in changes(s, phase, label(phase))}
            if index + 1 < len(history):
                assert following == history[index + 1]
            else:
                start = item["return"]
                if start is None:
                    assert not following
                else:
                    assert 8 <= start <= phase and (phase + 1 - start) % 4 == 0
                    assert following == history[start - 8]
    print("Direct rank permutations and topological deletion verified all 24 orders.")


if __name__ == "__main__":
    verify()
