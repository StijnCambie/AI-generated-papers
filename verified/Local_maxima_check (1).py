"""Reproduce the finite calculations in Strict local maxima of the mean subtree order.

Run with Python 3.9 or later and no flags. Only the standard library is needed.
All arithmetic is exact. Each enumerated graph has at most five vertices.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product


class Pair:
    """Value and derivative at z=1."""
    def __init__(self, value, derivative=0):
        self.v, self.d = F(value), F(derivative)

    def __repr__(self):
        return f"({self.v}, {self.d})"

    def __add__(self, other):
        if not isinstance(other, Pair):
            return Pair(self.v + other, self.d)
        return Pair(self.v + other.v, self.d + other.d)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.v, -self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Pair):
            return Pair(self.v * other, self.d * other)
        return Pair(self.v * other.v, self.d * other.v + self.v * other.d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return Pair(self.v / other.v,
                    (self.d * other.v - self.v * other.d) / other.v**2)

    def mean(self):
        return self.d / self.v


def components(vertices, edges):
    """Return one component label per vertex, or None if there is a cycle."""
    p = {v: v for v in vertices}
    for x, y in edges:
        a, b = p[x], p[y]
        if a == b:
            return None
        p = {v: a if label == b else label for v, label in p.items()}
    return p


@cache
def forests(m):
    """Enumerate forests with 1 to 3 components. The terminals are 0 and 1."""
    result = []
    for n in range(1, m + 1):
        for vertices in combinations(range(m), n):
            edges = [e for e in combinations(vertices, 2) if e != (0, 1)]
            for size in range(max(0, n - 3), n):
                for f in combinations(edges, size):
                    p = components(vertices, f)
                    if p is not None:
                        y = sum(a < 2 for a, b in f)
                        result.append((p, n - size, Pair(1, n), y, size - y))
    return result


def deletion_table(m):
    # Entry 0 of each row is the counting polynomial, entries 1 and 2
    # are weighted by the number of edges of types Y and Z respectively.
    table = {key: [Pair(0) for _ in range(3)] for key in "TLCD"}
    for p, k, w, y, z in forests(m):
        names = ""
        if k == 1:
            names = "T"
            if 0 in p:
                names += "L"
                if 1 in p:
                    names += "C"
        elif k == 2 and 0 in p and 1 in p and p[0] != p[1]:
            names = "D"
        for name in names:
            for j, count in enumerate([1, y, z]):
                table[name][j] += w * count
    T, L, C, D = (table[key][0] for key in "TLCD")
    Q = L * L + D * C
    table["Q"] = [Q] + [2 * L * table["L"][i] + D * table["C"][i]
                        + C * table["D"][i] for i in (1, 2)]
    print(f"\nm = {m}    sums of (1,X), (Y,XY), (Z,XZ)")
    nu, cov = {}, {}
    for key, (a, b, c) in table.items():
        print(key, a, b, c)
        nu[key] = [a.mean(), b.v / a.v, c.v / a.v]
        cov[key] = [(w.d - a.mean() * w.v) / a.v for w in (b, c)]
        if key != "D":
            assert min(cov[key]) >= F(2, 25) * (2 if key == "Q" else 1)
    for i in range(3):
        assert nu["T"][i] < 2 * nu["L"][i] < nu["Q"][i] + nu["C"][i]
        assert nu["C"][i] > 0
    assert min(2 * L.mean() - T.mean(), C.mean(),
               D.mean() + C.mean() - 2 * L.mean()) > F(1, 3)
    sizes = [2 * (m - 2), (m - 2) * (m - 3) // 2]
    limits = [cov["C"][i] / (sizes[i] - nu["C"][i+1]) for i in range(2)]
    print("Limits for Y and Z:", *limits)
    assert limits == {4: [F(1, 20), F(2, 15)], 5: [F(13, 476), F(3, 34)]}[m]
    return T, L, C, D, Q


@cache
def partitions(m, required):
    """Keep the partition of the required positions, allowing repeated vertices."""
    weights = Counter()
    for p, k, w, _, _ in forests(m):
        if not all(v in p for v in required):
            continue
        row = tuple(p[v] for v in required)
        if len(set(row)) == k:
            weights[tuple(row.index(x) for x in row)] += w
    return weights


# The final state is the connecting arc. Both terminals are used.
STATES = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 1)]


@cache
def matrix(m, x, y, i, j):
    req = [(v,) + tuple(k for k, a in enumerate((i, j)) if STATES[a][side])
           for side, v in enumerate((x, y))]
    total = Pair(0)
    for (p, a), (q, b) in product(*(partitions(m, v).items() for v in req)):
        # Add 10 to distinguish the component labels in the second copy.
        vertices = set(p) | set(v + 10 for v in q)
        edges = [(p[0], q[0] + 10)]
        if i == 4:
            edges.append((p[1], q[1] + 10))
        if j == 4:
            edges.append((p[-1], q[-1] + 10))
        if len(edges) + 1 == len(vertices) and components(vertices, edges):
            total += a * b
    return total


def verify(m):
    T, L, C, D, Q = deletion_table(m)
    U = L / (C - 1)
    V = (D + L * U) / C
    J = (T - L * U) / C
    lam = V.mean()
    assert C.v > 1 and J.v < 0 and J.d - lam * J.v > 0
    assert D.v / (C.v * V.v) > F(3, 10)
    assert Q.v / (C.v**2 * V.v) > F(9, 10)

    def arc(s, q):
        q = Pair(q, -s * q * C.mean())
        return (q, U * (1-q), U * (1-q), s * V - U * U * (1-q), Pair(1))

    def tests(k):
        for q in (0, C.v**(-k)):
            yield arc(k, q), k, 1
            yield tuple(a-b for a, b in zip(arc(k+1, q), arc(k, q))), 1, 0

    def ratio(B, r):
        denom = V.v * r + B.v
        assert denom > 0
        return (lam * B.v - B.d) / denom

    def between(adjacent, h):
        first = [(arc(0, 1), 0, 1)] if adjacent else list(tests(1))
        second = list(tests(h-2 if adjacent else 1))
        for x, y in product(range(3), repeat=2):
            if adjacent and (x, y) == (0, 0):
                continue
            for (u, a, b), (w, c, d) in product(first, second):
                B = sum(u[i] * w[j] * matrix(m, x, y, i, j)
                        for i, j in product(range(5), repeat=2)) / (C * C)
                yield ratio(B, a*d + b*c + 2*b*d)

    rows = {4: {5: (396, 43, 1131), 10: (966, 609, 1131)},
            5: {3: (253, 98, 737), 6: (555, 327, 737)}}
    for h, expected in rows[m].items():
        internal = min(ratio(D / C * sum(w[:4]), a+b) for w, a, b in tests(h-1))
        minima = [internal, min(between(True, h)), min(between(False, h))]
        row = tuple(int(10000 * v) for v in minima)
        print(f"Addition bounds for m = {m}, h = {h}:", *row)
        assert row == expected
        assert min(minima) > F(1, 250)
        if h == max(rows[m]):
            assert min(minima) > {4: F(6, 100), 5: F(3, 100)}[m]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify(4)
    verify(5)
    print("All checks passed.")
