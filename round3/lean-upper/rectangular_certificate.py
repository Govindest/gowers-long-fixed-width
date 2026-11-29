"""Check five width-four forbidden shapes by direct enumeration."""

from itertools import permutations

from tree_screen import path_tree, tripod


def sign(i, j):
    return (j > i) - (j < i)


def check_shape(b, c, edges):
    """Test all strict orders on each side and all assignments of four labels."""
    edges = sorted(edges, key=lambda e: -sum(y == e[0] or z == e[1] for y, z in edges))
    size = len(edges)
    ranks_checked = 0
    branches = 0
    for y_ranks in permutations(range(b)):
        for z_ranks in permutations(range(c)):
            ranks_checked += 1
            signs = [
                [(sign(y_ranks[y0], y_ranks[y1]), sign(z_ranks[z0], z_ranks[z1]))
                 for y0, z0 in edges[:j]]
                for j, (y1, z1) in enumerate(edges)
            ]
            labels = []
            order = []

            def extend(j):
                nonlocal branches
                if j == size:
                    return True
                for label in range(1, 5):
                    branches += 1
                    predecessors = []
                    successors = []
                    for i, (y, z) in enumerate(signs[j]):
                        x = sign(labels[i], label)
                        if (x > 0) + (y > 0) + (z > 0) >= 2:
                            predecessors.append(i)
                        elif (x < 0) + (y < 0) + (z < 0) >= 2:
                            successors.append(i)
                        else:
                            break
                    else:
                        before = {i: rank for rank, i in enumerate(order)}
                        left = 1 + max((before[i] for i in predecessors), default=-1)
                        right = min((before[i] for i in successors), default=j)
                        if left <= right:
                            labels.append(label)
                            order.insert(left, j)
                            if extend(j + 1):
                                return True
                            order.pop(left)
                            labels.pop()
                return False

            if extend(0):
                points = [(labels[i], y_ranks[edges[i][0]], z_ranks[edges[i][1]])
                          for i in order]
                return ranks_checked, branches, points
    return ranks_checked, branches, None


def main():
    cases = [(str(lengths), tripod(lengths)) for lengths in ((2, 2, 3), (1, 3, 4), (1, 2, 6))]
    cases += [(str(length), path_tree(length, (0, length), long_leaf=True))
              for length in (3, 4)]
    for name, shape in cases:
        ranks, branches, witness = check_shape(*shape)
        print(name, ranks, branches, witness, flush=True)
        assert witness is None


if __name__ == "__main__":
    main()
