"""Finite consistency tests only. No asymptotic claim follows from these tests."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations

for d in range(2, 101):
    m = d - 1
    r, p = F(d + 1, 2), F(d + 1, m)
    assert r / p == r - 1 == F(m, 2)
    assert 1 / r + 1 / p == 1
    assert 1 / p == F(d - 1, d + 1)
    for n in range(d + 2, d + 20):
        for j in range(d + 2, n + 1):
            assert F(comb(n,j),comb(n,j-1)) == F(n-j+1,j)
            assert F(comb(n,j),factorial(n)) == F(1,factorial(j)*factorial(n-j))

# Check the counting identity exactly by averaging over every subset of
# a small discrete planar population in general position, without replacement.
points = [(0,0),(10,0),(1,11),(11,12),(2,3),(7,6),(4,7),(8,2)]
def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
assert all(cross(*t) for t in combinations(points,3))
def hull(sample):
    def chain(order):
        h = []
        for x in order:
            while len(h)>1 and cross(h[-2],h[-1],x)<=0:
                h.pop()
            h.append(x)
        return h[:-1]
    return chain(sorted(sample))+chain(sorted(sample,reverse=True))
for n in range(3,len(points)+1):
    for k in range(3,n+1):
        actual = sum(len(hull(s))==k for s in combinations(points,n))
        counted = 0
        for s in combinations(points,k):
            h = hull(s)
            if len(h)!=k:
                continue
            inside = sum(all(cross(a,b,x)>0 for a,b in zip(h,h[1:]+h[:1])) for x in points)
            counted += comb(inside,n-k)
        assert counted == actual
print("Scale, label, factorial and finite hull checks passed.")
