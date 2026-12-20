# Exact rational comparison on panels 0 to 6 with the reference on an axis.
from fractions import Fraction as F
import struct
from math import isqrt,prod
from pathlib import Path
rt=Path(__file__).parent
def read(i):
    B=[]
    with open(rt/'fields'/('panel_%02d.bin'%i),'rb') as f:
        assert struct.unpack('<i6d',f.read(52))[0]==i
        for j in range(40):
            a,b,c,e=struct.unpack('<3iq',f.read(20)); n=a*b*c
            t=struct.unpack('<%dq'%n,f.read(8*n))
            B.append(((a,b,c),t,e))
        assert not f.read(1)
    return B
U=1<<31
def check(i):
    X=read(i)
    def val(j,b=0):
        (_,w,e)=X[j]
        return max(abs(F(min(w)-e,U)-b),abs(F(max(w)+e,U)-b))
    P=val(4)*F(1002005,1000000)
    co=val(8,1)*F(1005,1000)+F(5,1000)
    ct=max(val(i) for i in [25,26,27])*F(1005,1000)
    xi=val(21,1)+F(575,1000000)
    eg=max(val(i,1) for i in [15,16,17])
    df=0
    for j,k in enumerate([28,31,33]):
        (a,b,c),w,e=X[k]
        assert b>1 and (c>1 or j==0)
        er=0
        for p,m in enumerate(w):
            x=F((p//c)%b,3*(b-1));y=F(p%c,2*max(1,c-1))
            z=(x,(1-x)*y,(1-x)*(1-y))[j]
            er=max(er,abs(F(m,U)-F(7,15)+F(25,21)*z))
        df+=(er+F(e,U))**2
    df+=F(2,3)*max(val(j,-F(25,21)) for j in [29,30,32])**2
    ef=F(isqrt(int(10**18*df))+1,10**9)
    eps=F(68,10000)+ef+F(1684,1000)*(eg+F(501,1000000))
    assert P<=F(4,10**7) and ct<=F(15,10**8)
    assert co<=F(6,1000) and co+P*(1+co)<=F(61,10000)
    assert eps<=F(111,10000) and xi<=F(8,10000)
    print(i,*(int(10**9*a)+1 for a in (ef,eg,eps,P,co,ct,xi)))
for i in range(7):check(i)
for k in range(4096):
    x=F(k,4096);y=F(k+1,4096)
    d=F(1,5)*((1-y)**2+4*x**2)
    a=max(abs((1-q)**3-4*q**3) for q in (x,y))
    assert a*y**3*(1-x)**3 < 5*F(112,1000)*d**3
print("scalar ok")

