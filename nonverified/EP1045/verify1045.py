from fractions import Fraction as Q
from math import lcm
from operator import mul

def scale(v):
    D = lcm(*(x.denominator for x in v))
    return D, [x.numerator * (D // x.denominator) for x in v]

def tail(a, r, R, y):
    if r + y >= 1:
        return 0
    C = Q(17, 10)
    if a == 8:
        return 2*R*(C-r-y) / ((r+y)*(7*r/8+y))
    p = a + (a*y)//R
    if p+1 > a/r:
        return 0
    return 2*a*(C*a/r-p-1) / (p*(p+1))

def g(s, x):
    if s <= x:
        return (1-x)**2*s**2/(2*x) + Q(71,1000)*s**4/x**3
    return Q(1571,1000)*s - x - (1-x/2)*s**2

Y = [Q(i,256)**2 for i in range(257)]
S = [(786*y-77*y**3)/1000 for y in Y]
tests = [([s*s+s**4 for s in S], Q(3,4), 1)]
for j in range(4,55):
    x = Q(j,64)**2
    v = (1-x)/(1+x)
    L = x-1 + 2*sum(v**k/k for k in range(1,64,2))
    tests.append(([g(s,x) for s in S], L-Q(1,j*j), (1-x)**2/2))

rows = []
for G, B, D in tests:
    d, w = scale([b-a for a,b in zip(G,G[1:])])
    rows.append((d,w,B,D))

count = 0
for r,R in zip(Y[1:],Y[2:]):
    t = min(Q(1,3), 9*R/(10+9*R))
    for a in range(1,9):
        e, m = scale([tail(a,r,R,y) for y in Y[:-1]])
        for d,w,B,D in rows:
            if 100*sum(map(mul,m,w)) >= 99*d*e*(B-t*D):
                raise ArithmeticError(r,a,B)
            count += 1
print(count, "checks passed")
