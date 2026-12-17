"""Reproduce the 3-uniform Soltes hypergraph and check all 288 deletions.

Run with Python 3.10 or later. No packages or input files are needed.
With --write-edges, also write Soltes288_edges.txt (one triple per line).
Vertex 1 is the identity. The other vertices are numbered in breadth-first
order, multiplying on the right by a, then b.
"""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def permutation(*cycles):
    p = list(range(16))  # 0 is an unused fixed point.
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            p[i] = j
    return tuple(p)


def product(g, h):
    return tuple(g[i] for i in h)  # g after h


def construct():
    a = permutation((1, 5), (4, 8), (7, 11), (10, 2))
    b = permutation((1, 2, 3), (4, 5, 6), (7, 8, 9), (10, 11, 12), (13, 14, 15))
    identity = tuple(range(16))
    group = [identity]
    index = {identity: 1}
    for g in group:  # Python visits newly appended elements as well.
        for h in (a, b):
            gh = product(g, h)
            if gh not in index:
                group.append(gh)
                index[gh] = len(group)
    first, second = set(), set()
    for g in group:
        ga, gb = product(g, a), product(g, b)
        first.add(tuple(sorted((index[g], index[ga], index[gb]))))
        second.add(tuple(sorted((index[g], index[gb], index[product(gb, b)]))))
    return set(index.values()), first, second


def profile(vertices, triples):
    """Count unordered pairs by distance via simultaneous breadth-first search.

    Bit j of ball[i] records membership of j in the current ball about i.
    Each round uses only the preceding balls and all surviving triples.
    """
    ball = {i: 1 << i for i in vertices}
    pairs_left = comb(len(vertices), 2)
    counts = []
    while pairs_left:
        new = ball.copy()
        for i, j, k in triples:
            union = ball[i] | ball[j] | ball[k]
            new[i] |= union
            new[j] |= union
            new[k] |= union
        ordered = sum(new[i].bit_count() - ball[i].bit_count() for i in vertices)
        require(ordered > 0, "Disconnected hypergraph")
        require(ordered % 2 == 0, "Asymmetric distances")
        counts.append(ordered // 2)
        pairs_left -= ordered // 2
        ball = new
    return tuple(counts)


def wiener(counts):
    return sum(i * count for i, count in enumerate(counts, start=1))


def shadow(triples):
    return {pair for edge in triples for pair in combinations(edge, 2)}


def main():
    vertices, first, second = construct()
    edges = first | second
    require(vertices == set(range(1, 289)), "Unexpected group order")
    require((len(first), len(second), len(edges)) == (288, 96, 384), "Edge orbits")
    require(all(len(set(e)) == 3 for e in edges), "Uniformity")
    degree = Counter(v for e in edges for v in e)
    require(degree == {v: 4 for v in vertices}, "Regularity")
    require(shadow(first) == shadow(edges), "The two shadows should coincide")

    full = profile(vertices, edges)
    print("288 vertices, 384 triples, degree 4")
    print("H          ", full, "W =", wiener(full))
    require(wiener(full) == 260352, "Original Wiener index")

    for v in sorted(vertices):
        surviving = {e for e in edges if v not in e}
        deleted = profile(vertices - {v}, surviving)
        require(wiener(deleted) == wiener(full), f"W changed at vertex {v}")
        if v == 1:
            reference = deleted
            print("H - v      ", deleted, "W =", wiener(deleted))
            base = {e for e in first if v not in e}
            before = profile(vertices - {v}, base)
            print("H0 - v     ", before, "W =", wiener(before))
            # The first four vertex labels are the identity, a, b and ab.
            require(shadow(surviving) - shadow(base) == {(2, 4)}, "Restored pair")
            require(wiener(before) - wiener(deleted) == 36, "Correction")
        require(deleted == reference, f"Distance counts changed at vertex {v}")
    print("All 288 deletions are connected and have the same distance counts.")

    if "--write-edges" in sys.argv:
        path = Path("Soltes288_edges.txt")
        path.write_text("".join(f"{i} {j} {k}\n" for i, j, k in sorted(edges)),
                        encoding="ascii")
        print("Wrote", path)


if __name__ == "__main__":
    main()
