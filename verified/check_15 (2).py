"""Verify all 75 nonedges independently, using only Python 3.10+ and integers.

Vertices 5*i,...,5*i+4 form copy i, with terminals 5*i and 5*i+1.
For a set S, t[S] counts the spanning trees of G[S].  The bit mask of S
has bit i set precisely when S contains vertex i.
"""
from collections import Counter
from itertools import combinations

n = 15
edges = {tuple(sorted((5*i + 1, (5*i + 5) % n))) for i in range(3)}
for i in range(3):
    edges.update(combinations(range(5*i, 5*i + 5), 2))
    edges.remove((5*i, 5*i + 1))
missing = sorted(set(combinations(range(n), 2)) - edges)
assert len(missing) == 75
neighbors = [0]*n
for u, v in edges:
    neighbors[u] |= 1 << v
    neighbors[v] |= 1 << u

# Cut the first edge on the path from x to y.  Bits x and y denote
# the first two vertices of S, and B is the component containing y.
t = [0]*(1 << n)
for S in range(1, 1 << n):
    x = S & -S
    if S == x:
        t[S] = 1
        continue
    y = (S ^ x) & -(S ^ x)
    free = S ^ x ^ y
    D = free
    while True:
        B = y | D
        t[S] += t[B]*t[S ^ B]*(B & neighbors[x.bit_length()-1]).bit_count()
        if not D:
            break
        D = (D-1) & free
N = sum(t)
R = sum(c*S.bit_count() for S, c in enumerate(t))
assert (N, R) == (7831428, 106725798)
print(f"Original graph: {N} trees, total order {R}")

# Subset sums count subtrees supported inside any given set.
count = t.copy()
order = [S.bit_count()*c for S, c in enumerate(t)]
for i in range(n):
    bit = 1 << i
    for S in range(1 << n):
        if S & bit:
            count[S] += count[S ^ bit]
            order[S] += order[S ^ bit]

# Cutting the new edge uv leaves disjoint trees through u and v.
# For fixed first support A, the second is in its complement B and
# contains v. Subtract the choices supported inside B minus v.
results = Counter()
for u, v in missing:
    a = b = 0
    for A, c in enumerate(t):
        if c and A & (1 << u) and not A & (1 << v):
            B = ((1 << n) - 1) ^ A
            D = B ^ (1 << v)
            k = count[B] - count[D]
            a += c*k
            b += c*(k*A.bit_count() + order[B] - order[D])
    assert b*N < a*R, (u, v, a, b)
    results[a, b] += 1
print("Multiplicity    New trees    Total order of new trees")
for (a, b), multiplicity in sorted(results.items()):
    print(f"{multiplicity:12d} {a:12d} {b:27d}")
assert len(results) == 6 and sum(results.values()) == 75
print("All 75 additions strictly decrease the mean subtree order.")
