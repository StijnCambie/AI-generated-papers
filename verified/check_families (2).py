"""Exact certificate for both infinite families. Python 3.10+, standard library.

The four possible endpoint bits of a broken arc are 00, 01, 10, 11.
A fifth state, denoted '*', connects the two ends of the arc.
No bound on the number of copies is used. See the accompanying proof.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement


class Pair:
    """Value and derivative at z=1, with exact arithmetic."""
    def __init__(self, value=0, derivative=0):
        self.v, self.d = Q(value), Q(derivative)

    def __add__(self, other):
        return Pair(self.v + other.v, self.d + other.d)

    def __sub__(self, other):
        return Pair(self.v - other.v, self.d - other.d)

    def __mul__(self, other):
        return Pair(self.v * other.v, self.d * other.v + self.v * other.d)

    def __truediv__(self, other):
        return Pair(self.v / other.v, (self.d - self.v * other.d / other.v) / other.v)

    def __repr__(self):
        return f"({self.v}, {self.d})"


ZERO, ONE = Pair(), Pair(1)
BITS = list(product(range(2), repeat=2))
STATES = BITS + ['*']


def tau(S):
    """Spanning trees on S inside a complete graph missing edge 01."""
    k = len(S)
    full = 1 if k == 1 else k**(k-2)
    return full*(k-2)//k if {0, 1} <= S else full


@lru_cache(None)
def forests(m, required):
    """Partition required vertices. Give each other vertex to one part or omit it.

    A row lists the components, restricted to the required vertices, and
    the weight of all forests inducing precisely that partition. Each
    component must contain a required vertex.
    """
    required = sorted(required)
    optional = sorted(set(range(m)) - set(required))
    rows = []
    for labels in product(range(len(required)), repeat=len(required)):
        # Canonical component names in order of first appearance.
        if list(dict.fromkeys(labels)) != list(range(max(labels)+1)):
            continue
        parts = [set() for _ in range(max(labels)+1)]
        for x, j in zip(required, labels):
            parts[j].add(x)
        weight = ZERO
        for places in product(range(-1, len(parts)), repeat=len(optional)):
            groups = [part.copy() for part in parts]
            for x, j in zip(optional, places):
                if j != -1:
                    groups[j].add(x)
            n, count = 0, 1
            for group in groups:
                n += len(group)
                count *= tau(group)
            weight += Pair(count, n*count)
        rows.append((parts, weight))
    return rows


def basic(m):
    T = ZERO
    for bits in product(range(2), repeat=m):
        S = {v for v in range(m) if bits[v]}
        if S:
            T += Pair(tau(S), len(S)*tau(S))
    L = forests(m, frozenset([0]))[0][1]
    C, D = [w for parts, w in forests(m, frozenset([0, 1]))]
    return T, L, C, D


def is_tree(left, right, links):
    """The vertices are local components. Each link joins a left and right part."""
    if len(left) + len(right) != len(links)+1:
        return False
    color = list(range(len(links)+1))
    for x, y in links:
        i = next(i for i, S in enumerate(left) if x in S)
        j = next(j for j, S in enumerate(right, len(left)) if y in S)
        a, b = color[i], color[j]
        if a == b:
            return False
        color = [a if c == b else c for c in color]
    return True


@lru_cache(None)
def entry(m, x, y, state0, state1):
    """Unnormalised weight of the two marked copies for a pair of arc states."""
    left, right, links = {x}, {y}, [(x, y)]
    for i, state in enumerate((state0, state1)):
        if state == '*':
            links.append((i, i))
            state = (1, 1)
        if state[0]:
            left.add(i)
        if state[1]:
            right.add(i)
    total = ZERO
    for A, a in forests(m, frozenset(left)):
        for B, b in forests(m, frozenset(right)):
            if is_tree(A, B, links):
                total += a*b
    return total


def verify(m, h):
    T, L, C, D = basic(m)
    U = L/(C-ONE)
    V = (D+L*U)/C
    J = (T-L*U)/C
    lam = V.d/V.v
    assert V.v > 0 and J.v < 0 and J.d - lam*J.v > 0
    print(f"m={m}, r>={h}, T={T}, L={L}, C={C}, D={D}, lambda={lam}")

    def score(B):
        return lam*B.v - B.d

    def arc(s, q):
        # q is a formal variable standing for C(1)^(-s) after differentiation.
        q = Pair(q, -s*q*C.d/C.v)
        tail = U*(ONE-q)
        return [q, tail, tail, Pair(s)*V-U*tail, ONE]

    def rays(k):
        # At either endpoint for q, take the value at k and the slope in s.
        for q in (0, 1/C.v**k):
            a, b = arc(k, q), arc(k+1, q)
            yield a
            yield [y-x for x, y in zip(a, b)]

    def cross(x, y, A, B):
        return sum((a*b*entry(m, x, y, i, j)
                    for i, a in zip(STATES, A) for j, b in zip(STATES, B)), ZERO)/(C*C)

    # Printed lower bounds in hundredths, in the order 00, 01, 02, 11, 12, 22.
    if m == 4:
        lower = 140
        adjacent_bounds = (None,505,22,1448,775,311)
        distant_bounds = (664,1425,908,664,908,718)
    else:
        lower = 30
        adjacent_bounds = (None,129,15,197,132,31)
        distant_bounds = (231,296,213,231,213,144)

    def verify_bound(value, hundredths):
        if not (0 < hundredths < 100*value < hundredths+1):
            raise ArithmeticError((value, hundredths))

    internal = min(score(D*sum(A[:4], ZERO)/C) for A in rays(h-1))
    verify_bound(internal, lower)
    print("  same copy:", internal)
    for k, (x, y) in enumerate(combinations_with_replacement(range(3), 2)):
        distant = min(score(cross(x, y, A, B)) for A, B in product(rays(1), rays(1)))
        verify_bound(distant, distant_bounds[k])
        adjacent = None
        if (x, y) != (0, 0):
            adjacent = min(score(cross(x, y, arc(0, 1), B)) for B in rays(h-2))
            verify_bound(adjacent, adjacent_bounds[k])
        print(f"  {x}{y}  adjacent {adjacent}, nonadjacent {distant}")
    if m == 5:
        # Recover the unnormalised counts for the small example as a cross-check.
        print("  Three copies:")
        print("    original", Pair(3)*(T+L*L*(ONE+C)+D*C*C))
        print("    internal", D*C*C*sum(arc(2, 1/C.v**2)[:4], ZERO))
        for x, y in combinations_with_replacement(range(3), 2):
            if (x, y) != (0, 0):
                print(f"    {x}{y}", cross(x, y, arc(0, 1), arc(1, 1/C.v))*C*C*C)


if __name__ == '__main__':
    verify(4, 5)
    verify(5, 3)
    print("All required coefficients are strictly positive.")
