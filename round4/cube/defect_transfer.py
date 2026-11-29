"""Finite-state exclusion of opposite-parity repeats at distance three."""

import json
from itertools import permutations
from pathlib import Path

from path_language import realizations


def dominates(p, q):
    return sum(a < b for a, b in zip(p, q)) >= 2


def pattern(i):
    return 0 if i == 0 else (1, 2, 0, 3)[(i - 1) % 4]


def normalized(points):
    yrank = {rank: i for i, rank in enumerate(sorted({p[1] for p in points}))}
    zrank = {rank: i for i, rank in enumerate(sorted({p[2] for p in points}))}
    return tuple((x, yrank[y], zrank[z]) for x, y, z in points)


def extend_state(state, number, color, forget):
    # The new edge shares its row with its predecessor for odd indices,
    # and its column for even indices. The other axis gains a new rank.
    varying = 2 if number % 2 else 1
    order = {p: sum(dominates(q, p) for q in state) for p in state}
    slots = 1 + max(p[varying] for p in state)
    for pos in range(slots + 1):
        newp = (color, state[-1][1], pos) if varying == 2 else (color, pos, state[-1][2])

        def lifted(p):
            if varying == 2:
                return (p[0], p[1], p[2] + (p[2] >= pos))
            return (p[0], p[1] + (p[1] >= pos), p[2])

        lower, upper = -1, len(state)
        for p in state:
            changed = lifted(p)
            if dominates(changed, newp):
                lower = max(lower, order[p])
            elif dominates(newp, changed):
                upper = min(upper, order[p])
            else:
                break
        else:
            if lower < upper:
                retained = state[:4] + state[5:] if forget else state
                yield normalized(tuple(lifted(p) for p in retained) + (newp,))


def build_certificate():
    certificate = []
    for label in permutations(range(4)):
        for d in (1, 3):
            assert next(realizations(tuple(label[pattern(i)] for i in range(d + 3)) +
                                     (label[pattern(d)],)), None) is None

        labels8 = tuple(label[pattern(i)] for i in range(8))
        states = {tuple(zip(labels8, y, z)) for y, z in realizations(labels8)}
        history = []
        seen = {}
        for n in range(8, 30):
            packet = (n % 4, frozenset(states))
            if not states or packet in seen:
                certificate.append({
                    "labels": label,
                    "sets": history,
                    "return": seen.get(packet),
                })
                break
            seen[packet] = n
            history.append(sorted(states))
            if n % 2 == 0:
                assert all(next(extend_state(a, n, label[pattern(n - 3)], False), None)
                           is None for a in states)
            states = {after for state in states
                      for after in extend_state(state, n, label[pattern(n)], True)}
        else:
            raise AssertionError(f"Unclosed search for {label}")
    return certificate


if __name__ == "__main__":
    certificate = build_certificate()
    payload = json.dumps(certificate, separators=(",", ":")) + "\n"
    Path(__file__).with_name("TRANSFER_CERT.json").write_text(payload)
    print("Literal label orders:", len(certificate))
    print("Nonempty eight-edge initializations:", sum(bool(k["sets"]) for k in certificate))
    print("Last phase ever examined:", max(len(k["sets"]) + 7 for k in certificate))
    print("Total tracked states, with repetitions across phases:", sum(
        len(stage) for label in certificate for stage in label["sets"]))
