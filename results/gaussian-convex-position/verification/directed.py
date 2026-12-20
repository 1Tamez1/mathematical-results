"""Directed fixed-point enclosures for the constants in the supplement on power corrections.

Only integer arithmetic, exact Fraction arithmetic, and integer square roots.
No transcendental library or floating-point math is used for the proof.
"""
from fractions import Fraction as F
from math import factorial, isqrt

from os import environ
DIGITS = int(environ.get("INTERVAL_DIGITS", "210"))
assert 55 <= DIGITS <= 260
SCALE = 10 ** DIGITS

class Interval:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        b = iv(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)
    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        if isinstance(other, int):
            if other < 0:
                return Interval(self.hi*other, self.lo*other)
            return Interval(self.lo*other, self.hi*other)
        b = iv(other)
        values = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(values)//SCALE, -((-max(values))//SCALE))
    __rmul__ = __mul__

    def __truediv__(self, other):
        b = iv(other)
        assert b.hi < 0 or b.lo > 0
        return self * Interval(SCALE**2//b.hi, -((-SCALE**2)//b.lo))

    def __rtruediv__(self, other):
        return iv(other) / self

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        if k == 0:
            return iv(1)
        if k == 1:
            return self
        h = self**(k//2)
        return h*h if k%2 == 0 else h*h*self

def iv(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, (int, F))
    return Interval((x.numerator*SCALE)//x.denominator,
                    -((-x.numerator*SCALE)//x.denominator))

def show(name, x, places=25, require_narrow=True):
    assert 0 < places < DIGITS
    def fmt(m):
        sign = '-' if m < 0 else ''
        a,b = divmod(abs(m),10**places)
        return sign + str(a) + '.' + str(b).zfill(places)
    d = 10**(DIGITS-places)
    print(name, '['+fmt(x.lo//d)+', '+fmt(-((-x.hi)//d))+']')
    assert not require_narrow or x.hi-x.lo < d

class Poly:
    """Interval polynomial on [0,1]. A uniform error can go in its constant."""
    def __init__(self, coeff):
        self.v = [iv(c) for c in coeff]

    def __neg__(self):
        return Poly([-x for x in self.v])

    def __add__(self, b):
        if not isinstance(b, Poly):
            return Poly([self.v[0]+b]+self.v[1:])
        if len(self.v) < len(b.v):
            return b+self
        return Poly([x+y for x,y in zip(self.v,b.v)] + self.v[len(b.v):])
    __radd__ = __add__

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return other_poly(b) + (-self)

    def __mul__(self,b):
        if not isinstance(b, Poly):
            return Poly([x*b for x in self.v])
        v = [iv(0)]*(len(self.v)+len(b.v)-1)
        for i,x in enumerate(self.v):
            if x.lo == x.hi == 0:
                continue
            for j,y in enumerate(b.v):
                if y.lo or y.hi:
                    v[i+j] = v[i+j] + x*y
        return Poly(v)
    __rmul__ = __mul__

    def __pow__(self,k):
        assert isinstance(k,int) and k >= 1
        return self if k == 1 else self*(self**(k-1))

    def end(self):
        return sum(self.v)

    def avg(self):
        return sum(x*F(1,i+1) for i,x in enumerate(self.v))

def other_poly(b):
    return b if isinstance(b,Poly) else Poly([b])

def atan_inverse(q):
    n = 100
    a = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))
    err = F(1,(2*n+1)*q**(2*n+1))
    return iv(a)+Interval(0,iv(err).hi)

pi = 16*atan_inverse(5)-4*atan_inverse(239)
assert 3*SCALE < pi.lo <= pi.hi < 4*SCALE

def root(x):
    x=iv(x)
    assert x.lo>=0
    return Interval(isqrt(x.lo*SCALE),isqrt(x.hi*SCALE)+1)

def exp_small(x):
    # Taylor remainder <= 2*(1/8)^25/25! before the ten squarings.
    assert -128*SCALE<=x.lo<=x.hi<=128*SCALE
    y=x*F(1,1024)
    h=iv(1)
    for j in range(24,0,-1):
        h=1+y*h*F(1,j)
    delta=iv(F(2,8**25*factorial(25))).hi
    h+=Interval(-delta,delta)
    for _ in range(10):
        h=h*h
    return h
