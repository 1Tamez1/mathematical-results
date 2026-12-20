# Exact rational bracket for the pole coefficient and the trial area.
from fractions import Fraction as F
import json,re,hashlib
from pathlib import Path
from math import prod
def root(x,n):
    scale=10**45
    a,b=0,100*scale
    while b-a>1:
        m=(a+b)//2
        if F(m,scale)**n<x:a=m
        else:b=m
    assert F(a,scale)**n<x<=F(b,scale)**n
    return F(a,scale),F(b,scale)
r=json.loads(Path('trial-gauge.json').read_text())
assert len(r['poles'])==353 and all(m>0 and p>=3 for m,h,p,*_ in r['poles'])
n=sum(3*v*((j==0)+(-1)**k*(i==0)) for i,j,k,v in r['jac'])
assert n==-5443269490638072838341812714235
def atan(z,k):return sum(F((-1)**i,z**(2*i+1)*(2*i+1)) for i in range(k))
pi=[16*atan(5,40+i)-4*atan(239,41-i) for i in range(2)]
A=[F(9,2)*root(F(2,3)**9,2)[i]*(F(1,2)+root(3**9,4)[1-i]*F(n,2**114)) for i in range(2)]
M=[F(32,7)*pi[i]*root(F(7,2)/A[1-i]**2,5)[i] for i in range(2)]
print('vertex',n,'a',A,'mass',M)
assert F('.36063434953565731370')<A[0]<A[1]<F('.36063434953565731371')
assert F('27.745246264839506')<M[0]<M[1]<F('27.745246264839507')
assert F('27.74524626463')<M[0]-F('2.03e-10')<M[1]+F('2.03e-10')<F('27.74524626505')
s,u,v=F(3,4),F(1,3),F(1,2)
assert u==(1-u)*v and s*(1+(1-u)*(1-v))==1
print('boundary and mass OK',flush=True)
