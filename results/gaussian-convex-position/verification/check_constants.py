"""Deterministic interval check for the two numerical constants in the manuscript.

This program is evidence about the displayed arithmetic, not a proof of the
probability asymptotic.  It uses rational interval operations and runs in a
few seconds with Python 3.  It has no random input.
"""
from directed import F, factorial, isqrt, Interval, iv, Poly, SCALE, pi, show
DEG = 128
show("pi",pi)

# Both tail estimates use sum_{k>N} 12^k/k! <= 2*12^(N+1)/(N+1)!.
radius = iv(F(54*12**(DEG+1),factorial(DEG+1))).hi
tail = Interval(-radius,radius)
assert DEG > 24

# Euler's product. Store a + b*alpha in Q[alpha]/(alpha^2-3*alpha+6).
a,b = iv(0),iv(0)
u,v = 1,0
for m in range(DEG//2+1):
    w = ((-1)**m)*(pi**(2*m))*F(1,factorial(2*m+1))
    a,b = a+u*w,b+v*w
    u,v = -6*v,u+3*v
# Bound the omitted norm directly using |alpha|=sqrt(6).
# For the included complex number use its norm squared with rational rounding.
norm = a*a+3*a*b+6*b*b
assert 0 < norm.lo and norm.hi < 10000*SCALE and radius < SCALE
norm = norm + 201*tail
root = isqrt(2*SCALE*SCALE)
sqrt2 = Interval(root,root+1)
lead = 1/(sqrt2*4*pi*pi*norm)
show("K*",lead)

# Fundamental solutions at theta=pi, variable s=(theta-pi)/pi in [0,1].
def basis(d0,d2):
    # Even derivatives of the solution are bounded at pi by 5^m at order 2m.
    d = [d0,0,d2,0]
    while len(d)<=DEG+3:
        d.append(-3*d[-2]-6*d[-4])
    assert all(abs(x) <= 5**(k//2) for k,x in enumerate(d))
    return [Poly([d[k+j]*pi**k*F(1,factorial(k)) for k in range(DEG+1)]) + tail
            for j in range(4)]

U,V = basis(1,0),basis(0,1)
a,b,c,d = U[1].end(),V[1].end(),U[3].end(),V[3].end()
det = a*d-b*c
p = pi*b/det
q = -pi*a/det
R,Rp,Rpp,Rppp = [p*u+q*v for u,v in zip(U,V)]
def contains_zero(x):
    assert x.lo<=0<=x.hi
contains_zero(Rp.end())
contains_zero(Rppp.end()+pi)
contains_zero(R.avg()-F(1,6))
contains_zero(Rpp.avg())
show("R(0)",R.end())
show("R''(0)",Rpp.end())

# Gaussian contractions. Delta evaluation at the seam uses mid-values.
B,Bp,Bpp = [F(3,2)*u for u in (R,Rp,Rpp)]
C,Cp = Rpp,Rppp
Ereg = -2*Rpp-4*R-F(1,3)
vg = C.end()**2 + 2*(B.end()**2+Bpp.end()**2)
vg += 2*(Ereg*(B**2+2*Bp**2+Bpp**2)).avg()
vg += 4*(B*C**2+2*Bp*C*Cp+Bpp*Cp**2).avg()

# Signed polynomial quadrature for gamma marks, exact through degree 4.
def moment(k):
    return F(factorial(k+1),2**k)
def weights():
    for x in range(5):
        h = [F(1)]
        for y in range(5):
            if y == x:
                continue
            h = [(l-y*r)/(x-y) for l,r in zip([F(0)]+h,h+[F(0)])]
        yield sum(z*moment(i) for i,z in enumerate(h))
w = list(weights())
for k in range(5):
    assert sum(a*x**k for x,a in enumerate(w)) == moment(k)

def kernel(x,y):
    return ((x*y-3*(x+y)+3)*R+(x*y-x-y)*Rpp
            - F(2*x*y,3)+x+y-1)

diag = [kernel(x,x).end() for x in range(5)]
qmean = sum(a*t for a,t in zip(w,diag))
qvar = sum(a*t**2 for a,t in zip(w,diag))-qmean**2
mixed = iv(0)
fourth = qvar*F(1,2)
sixth = iv(0)
for x,wx in enumerate(w):
    H = (3*x-3)*R+x*Rpp
    Hp = (3*x-3)*Rp+x*Rppp
    Mreg = -2*Rpp-4*x*R-1+F(2*x,3)
    contains_zero(Mreg.avg()+1)
    g3 = -H.end()**2 - (Mreg*(H**2+Hp**2)).avg()
    g1 = -C.end()*(x-1)
    mixed += wx*(g3+diag[x]*g1)
    for y,wy in enumerate(w[:x+1]):
        Qxy = kernel(x,y)
        wt = wx*wy*(1 if x==y else 2)
        contains_zero(Qxy.avg()+F((x-1)*(y-1),2))
        Q2 = Qxy**2
        fourth -= wt*Q2.avg()
        sixth += wt*(diag[x]*diag[y]*Qxy.avg()+F(2,3)*(Q2*Qxy).avg())

jump = -pi*pi*F(3,2)
b1 = jump+vg*F(1,2)+mixed+fourth+sixth
for name,x in [('jump',jump),('G^2/2',vg*F(1,2)),('third on G',mixed),
               ('fourth',fourth),('third twice',sixth),('b1',b1),('K* b1',lead*b1)]:
    show(name,x)

# Local large-deviation profile and cubic term.
profile=R*(1/R.end())
dprofile=Rp*(1/R.end())
speed=(R+Rpp)*(1/R.end())
sigma=F(3,2)*R.end()
rate=1/(2*sigma)
I=(profile**2+4*profile*speed+speed**2+3*dprofile**2).avg()/3
contains_zero(I-rate)
third=(-14*profile**3+6*profile**2*speed-6*profile*speed**2-4*speed**3).avg()/27
show("support variance",sigma)
show("tangent variance",-F(3,2)*Rpp.end())
show("point cost d^2",rate)
show("point cost d^3",third)
