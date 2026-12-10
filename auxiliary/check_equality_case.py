"""Finite cross-checks for the proof of Proposition 4.10. Python standard library.

The reduction to five ordered triples and localization to the two boundary
triples are proved in the manuscript. The tests here check the new case split,
the shared-boundary implication, and all coordinate matchings at equality.
"""
from itertools import combinations, permutations, product


def check_shared_boundary():
    # Every six-element order has a linear extension. Try every subset of
    # the 15 possible strict forward comparisons and keep transitive relations.
    vertices = set(range(6))
    pairs = list(combinations(range(6), 2))
    posets = boundaries = 0
    for mask in range(1 << len(pairs)):
        lt = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
        if any((a, c) not in lt for a, b in lt for d, c in lt if b == d):
            continue
        posets += 1
        triples = [set(t) for t in combinations(range(6), 3)
                   if not any(pair in lt for pair in combinations(t, 2))]
        for lower, upper in permutations(triples, 2):
            shared = lower & upper
            if len(shared) != 1:
                continue
            x, = vertices - (lower | upper)
            if any(x in triple for triple in triples):
                continue
            if sum((u, x) in lt for u in lower) < 2:
                continue
            if sum((x, v) in lt for v in upper) < 2:
                continue
            neighbors = {y for y in lower | upper if (x, y) not in lt and (y, x) not in lt}
            assert neighbors == shared
            boundaries += 1
    assert boundaries and posets == 4824
    return posets, boundaries


def max_outside_edges(q):
    pairs = list(combinations(range(q), 2))
    maximum = 0
    for mask in range(1 << len(pairs)):
        edges = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
        if any(all(edge in edges for edge in combinations(triple, 2))
               for triple in combinations(range(q), 3)):
            continue
        maximum = max(maximum, len(edges))
    return maximum


def check_pair_bounds():
    bounds = []
    for q in range(5):
        # Claim 1 bounds pairs in the union. Claim 2 bounds mixed pairs.
        # If all transitions overlap, the shared-boundary test and the
        # one-triple endpoint cases improve each outside degree to <= 1.
        m = 4 - q
        inside = 15 + 3 * m
        mixed = q if m == 0 else 2 * q
        bounds.append(inside + mixed + max_outside_edges(q))
    assert bounds == [27, 26, 26, 26, 23]
    return bounds


def check_coordinate_matchings():
    coordinates = range(3)
    nodes = list(product(range(5), coordinates))
    count = 0
    for matchings in product(permutations(coordinates), repeat=4):
        # Each tuple maps a vertex label to its incomparable partner's label
        # in the next layer. Transport first-layer labels along these bijections.
        names = [list(coordinates)]
        for matching in matchings:
            next_names = [None] * 3
            for old, new in enumerate(matching):
                next_names[new] = names[-1][old]
            names.append(next_names)
        for (i, a), (j, b) in product(nodes, repeat=2):
            given = (j >= i + 2 or (j == i + 1 and matchings[i][a] != b))
            canonical = (j >= i + 2 or (j == i + 1 and names[i][a] != names[j][b]))
            assert given == canonical
        count += 1
    assert count == 1296
    return count


if __name__ == '__main__':
    orders, boundaries = check_shared_boundary()
    print(f'Six-point naturally labeled posets: {orders}; shared-boundary configurations: {boundaries}')
    print('Upper bounds for A2 at q = 0,...,4:', check_pair_bounds())
    print('Four successive perfect matchings checked:', check_coordinate_matchings())
