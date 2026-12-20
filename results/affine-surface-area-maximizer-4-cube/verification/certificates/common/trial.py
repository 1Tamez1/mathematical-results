# Verification of the trial gauge: integer Chebyshev and Bernstein arithmetic.
# Python 3.12 and NumPy. Little-endian byte order. Assertions must be enabled.
import sys
if not __debug__ or sys.byteorder!="little":raise RuntimeError

from collections import defaultdict
from functools import lru_cache
import ctypes as ct
from pathlib import Path
import struct
from fractions import Fraction as F
from math import comb,isqrt
J=256; K=1<<J
D=2**114
LEVELS=(101,121,140,159,178)
EXTRA=-18
def keep(d):return LEVELS[d]+EXTRA
M=1023
def ceil(a,b):return -((-a)//b)
def pack(i,j,k):
    assert 0<=min(i,j,k) and max(i,j,k)<=M
    return (i<<20)+(j<<10)+k
def unpack(k):return k>>20,(k>>10)&M,k&M
def logwt(k,d):
    return (((k>>20)+((k>>10)&M)+(k&M))*d+23)//24 if d else 0
def weight(k,d):return 1<<logwt(k,d)
def external():
    lib=ct.CDLL(str(Path(__file__).with_name("cert.so")))
    f=lib.calc
    f.argtypes=[ct.c_int,ct.c_char_p,ct.c_int,ct.c_char_p,ct.c_int,
               ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_size_t)]
    f.restype=ct.c_void_p
    return f
kernel=external()
def data(a,d):
    z=a.z
    hist=defaultdict(int); ws=defaultdict(int);cs=defaultdict(int)
    o=[];m=n=l=0
    for k,b in z.items():
        i,j,h=unpack(k);l=max(l,i);m=max(m,j);n=max(n,h)
        c=abs(b)
        w=logwt(k,d)
        r=c.bit_length()+w
        hist[r]+=c<<w
        ws[r]+=1<<w
        cs[r]+=1
        o.append((r, k|((b<0)<<31),c))
    back=sorted(hist,reverse=True)
    buf=b"".join(struct.pack("<II",k,r)+v.to_bytes(40,"little") for r,k,v in sorted(o,reverse=True))
    return (l,m,n),buf,hist,ws,cs,back
def table(a,d):
    if d not in a._data:a._data[d]=data(a,d)
    return a._data[d]
def mult(a,b,d,lim):
    sa,ba,ha,wa,ca,aa=table(a,d)
    sb,bb,hb,wb,cb,ab=table(b,d)
    dims=[x+y+1 for x,y in zip(sa,sb)]
    assert max(dims)<=1024
    assert a.norm*b.norm < K*K*(1<<62)
    bn=0;bw=0;cc=0;i=0;er=0;ch=0;npair=0
    gn=sum(hb.values())
    for r in reversed(aa):
        while i<len(ab) and r+ab[i]>lim:
            t=ab[i]
            bn+=hb[t];bw+=wb[t];cc+=cb[t]
            i+=1
        er+=ha[r]*(gn-bn);ch+=wa[r]*bw
        npair+=ca[r]*cc
    # er is in K^2 units. ch counts rounding for the eight branches in K units.
    outn=ct.c_size_t()
    ptr=kernel(len(a.z),ba,len(b.z),bb,lim,*dims,ct.byref(outn))
    buf=ct.string_at(ptr,48*outn.value)
    cut=1<<(max(0,lim-J))
    z={}
    for k,c in struct.iter_unpack("<I4x40s",buf):
        v=int.from_bytes(c,'little',signed=True)
        if not v:continue
        w=abs(v)<<logwt(k,d)
        if w<cut:ch+=w # one instead of eight would suffice
        else:z[k]=v
    return z,er+8*K*ch
class C:
    __slots__=("d","z","e","norm","_data")
    def __init__(self,z=None,e=0,d=4):
        assert 0<=d<=4 and e>=0
        self.d=d; self.z=z or {};self.e=e;self._data={}
        self.norm=sum(abs(v)<<logwt(k,d) for k,v in self.z.items())+e
    @classmethod
    def mon(cls,k,c=K,e=0,d=4):
        return cls({k:c} if c else {},e<<logwt(k,d),d)
    @classmethod
    def rat(cls,num,den=1,d=4):
        a,b=divmod(num*K,den)
        return cls.mon(0,a,int(bool(b)),d)
    def degree(self,d):
        assert d<=self.d
        return self if self.d==d else C(self.z,self.e,d)
    def core(self):return C(self.z,0,self.d)
    def posnorm(self):return self.norm-abs(self.z.get(0,0))
    def norm0(self):return self.e+sum(map(abs,self.z.values()))
    def __neg__(self):return C({k:-v for k,v in self.z.items()},self.e,self.d)
    def __add__(self,q):
        if type(q) is int:q=C.mon(0,K*q)
        d=min(self.d,q.d)
        if len(self.z)<len(q.z):return q+self
        z=self.z.copy()
        for k,c in q.z.items():
            n=z.get(k,0)+c
            if n:z[k]=n
            elif k in z:del z[k]
        return C(z,self.e+q.e,d)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def scale(self,a,b=1):
        assert type(a) is int and type(b) is int and b>0
        if not a:return C(d=self.d)
        if a==b:return self
        z={};e=self.e*abs(a)
        if b==1:return C({i:v*a for i,v in self.z.items()},e,self.d)
        for k,v in self.z.items():
            w,r=divmod(v*a,b)
            if w:z[k]=w
            if r:e+=r<<logwt(k,self.d)
        return C(z,ceil(e,b),self.d)
    def prune(self,p):
        c=1<<(J-p);e=self.e
        z={}
        for k,v in self.z.items():
            w=abs(v)<<logwt(k,self.d)
            if w<c:e+=w
            else:z[k]=v
        return C(z,e,self.d)
    def __mul__(self,q):
        if type(q) is int:return self.scale(q)
        d=min(self.d,q.d)
        return self.mul(q,keep(d))
    __rmul__=__mul__
    def mul(self,q,p):
        d=min(self.d,q.d)
        if not self.z or not q.z:
            return C({},ceil(self.norm*q.norm,K),d)
        if len(self.z)>len(q.z):return q.mul(self,p)
        if len(self.z)==1 and 0 in self.z:
            rr=q.degree(d).scale(self.z[0],K)
            return C(rr.z,rr.e+ceil(self.e*q.norm,K),d).prune(p)
        z,e=mult(self,q,d,2*J-p)
        e+=self.e*q.norm+q.e*(self.norm-self.e)
        return C(z,ceil(e,K),d)
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:return C.mon(0,d=self.d)
        if n==1:return self
        h=self**(n//2)
        return (h*h)*self if n%2 else h*h
    def diff(self,i):
        assert 0<=i<=2 and self.d>=1
        z=defaultdict(int)
        delta=(1<<((2-i)*10))
        for k,v in self.z.items():
            n=(k//delta)&M
            u=k-n*delta
            if n%2:z[u]+=n*v
            for j in range(1+n%2,n,2):z[u+j*delta]+=2*n*v
        return C({k:v for k,v in z.items() if v},2600*self.e,self.d-1)

import json,hashlib
file=Path(__file__).parent/'trial-gauge.json'
src=file.read_bytes()
assert hashlib.sha256(src).hexdigest()=="48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44"
raw=json.loads(src)
N=1024
gap=3190
Q=1<<gap
L=14
rows=raw["poles"]
basis=raw["angular"]
assert max(m for m,h,p,r,w,a in rows)<=17*D and max(r for m,h,p,r,w,a in rows)<=11
rho=F(9,8)
assert rho**24>=16
assert all(0<=m<=17*D and 0<=h<L and p in (3,10) and 0<=r<=11 and w>0 for m,h,p,r,w,a in rows)
assert len(rows)<=1024 and len(basis)==L
assert max(abs(a) for m,h,p,r,w,a in rows) <= D<<60
assert max(abs(a) for row in basis for a in row[2:]) <= D<<60
assert {(i,j) for i,j,*_ in basis}=={(i,j) for i in range(6) for j in range(4) if 2*i+3*j<=10}
def boundfrac(f,d=Q):return ceil(f.numerator*d,f.denominator)
def lowfrac(f,d=Q):return (f.numerator*d)//f.denominator
def start():
    return [[0]*(N+1) for i in range(L)]
def addrec(row,i,x,m,r,c):
    # (1-z)^(m/D) (1-c*z)^(-r) x z^i
    b,e=c.numerator,c.denominator
    assert 0<=b<=e
    u0=(e+b)*D;v0=b*r*D-e*m;w0=b*(m+(1-r)*D)
    v=b*D;u=e*D
    xp=0
    for n in range(N+1-i):
        row[i+n]+=x
        xp,x=x,((n*u0+v0)*x+(w0-n*v)*xp)//((n+1)*u)
def combine(arr):
    out=start()
    for i,(_,_,*row) in enumerate(basis):
        for j,c in enumerate(row):
            a=out[j]
            out[j]=[x+y*c for x,y in zip(a,arr[i])]
    return [[v//D for v in a] for a in out]
def invden(arr):
    for i,(k,l,*_) in enumerate(basis):
        a=arr[i]
        for j in range(2*k+3*l):
            for n in range(1,N+1):a[n]+=a[n-1]
    return arr
MAX0=sum(abs(a) for m,h,p,r,w,a in rows)*max(abs(v) for row in basis for v in row[2:])
assert MAX0<=(D**2)<<86
def tailrule(rate,p=260):
    assert 0<rate<=F(27,40)
    # 2^86 C(n+37,37) rate^n, first n=N+1
    r=rate*F(N+39,N+2)
    assert r<1
    assert (1<<(p+87))*comb(N+38,37)*rate**(N+1)<1-r
def off():
    arr=start()
    for m,h,p,r,w,a in rows:
        x=Q*a*w**r//(D*(D+w)**r)
        addrec(arr[h],p,x,m,r,F(D,D+w))
    return invden(combine(arr))
def floorroot(x):return isqrt(x*Q)
def ceilroot(x):return isqrt(x*Q)+1
class Rad:
    def __init__(self,r):
        assert 0<r<1
        self.r=r;self.a=lowfrac(r);self.b=boundfrac(r)
        self.rad=[]
        l,h=self.a,self.b
        for i in range(113,-1,-1):
            l=floorroot(l);h=ceilroot(h)
            self.rad.append((i,l,h))
    @lru_cache(None)
    def pow(self,m):
        n=m//D
        u=lowfrac(self.r**n);v=boundfrac(self.r**n)
        for i,l,h in self.rad:
            if (m>>i)&1:u=u*l//Q;v=ceil(v*h,Q)
        assert v-u<=1<<64
        return u
def center(s):
    obj=Rad(s)
    arr=[start(),start()]
    for m,h,p,r,w,a in rows:
        assert p==3 or p==10
        b=w*s.denominator
        c=D*s.numerator
        x=obj.pow(m)*a*b**r//(D*(b+c)**r)
        addrec(arr[p==10][h],0,x,m,r,F(c,b+c))
    return [combine(a) for a in arr]

@lru_cache(None)
def li(i):
    if i==0:return (1,)
    m=2*i
    return tuple((-4)**j*m*comb(m+j,2*j)//(m+j) for j in range(m+1))
def polynomial(data):
    l=data["jac"]
    maxd=max(2*(i+j)+n for i,j,n,_ in l)
    h=defaultdict(lambda:[0]*(maxd+1))
    for i,j,n,v in l:
        for i0,j0,a,b,sign in ((i,j,4*j,4*i,1),(j,i,4*i,4*j,(-1)**n)):
            row=h[i0,j0]
            c=v*sign
            for k in range(n+1):
                row[k]+=c*((-1)**k)*comb(n+a,n-k)*comb(n+a+b+k,k)
    # components for one distinguished b and other c,d with u=c+d
    pair=defaultdict(int)
    for (i,j),row in h.items():
        p=row[:maxd-2*(i+j)+1]
        for m in range(2*i,-1,-1):
            v=li(i)[m]
            for n,u in enumerate(li(j)):
                v0=v*u
                for d,a in enumerate(p):
                    pair[m,n,d+2*j-n]+=v0*a
            p=[a-b for a,b in zip(p+[0],[0]+p)]
    m0=defaultdict(int)
    for (b,c,u),v in pair.items():
        if v:
            for j in range(u+1):
                m0[b,c+j,u-j]+=comb(u,j)*v
    # transposition symmetry c,d and sum over 3 pair partitions
    assert all(v==m0.get((b,d,c),0) for (b,c,d),v in m0.items())
    z=defaultdict(int)
    for (b,c,d),v in m0.items():
        if v:
            z[b,c,d]+=v;z[c,d,b]+=v;z[d,b,c]+=v
    return {i:v for i,v in z.items() if v}

from math import lcm
def read_poly():return polynomial(raw)
@lru_cache(None)
def affine(cc,dd):
    b=lcm(cc.denominator,dd.denominator)
    return int(cc*b),int(dd*b),b
@lru_cache(None)
def cheblist(c,d,n):
    # powers of c+d*cos, integer coefficients in row m denominator den**m
    a,b,p=affine(c,d);den=p*2
    table=[[1]]
    for m in range(1,n+1):
        u=table[-1];v=[0]*(m+1)
        for k,r in enumerate(u):
            v[k]+=2*a*r;v[k+1]+=b*r;v[abs(k-1)]+=b*r
        table.append(v)
    return den,table
def low(v,den,d=4):
    z={};e=0
    for k,t in v.items():
        w,r=divmod(t*K,den)
        if w:z[k]=w
        if r:e+=1<<logwt(k,d)
    return C(z,e,d)
def bern(n,a,tt):
    # sum a[i] x^i(1-x)^(n-i) to Cheb
    z=[0]*(n+1);h,t=tt
    for i,x in enumerate(a):
        if not x:continue
        for j in range(n-i+1):
            z[j+i]+=comb(n-i,j)*(-x if j%2 else x)
    out=[0]*(n+1)
    for i,r in enumerate(z):
        if not r:continue
        y=r*h**(n-i)
        for j,x in enumerate(t[i]):out[j]+=y*x
    return out
@lru_cache(5)
def angpoly(u_c,u_d,v_c,v_d):
    poly=read_poly();n=max(map(sum,poly.keys()))
    t1=cheblist(u_c,u_d,n)
    t2=cheblist(v_c,v_d,n)
    out=[]
    for m in range(n+1):
        tmp=[]
        for i in range(m+1):
            a=[poly.get((i,j,m-i-j),0) for j in range(m-i+1)]
            y=bern(m-i,a,t2)
            tmp.append([v*t2[0]**i for v in y]+[0]*i)
        z={}
        for j in range(m+1):
            y=bern(m,[v[j] for v in tmp],t1)
            for i,r in enumerate(y):
                if r:z[pack(0,i,j)]=r
        out.append(z)
    return n,t1[0]*t2[0],out
def base(par):
    n,w,data=angpoly(*par[2:])
    y,t=cheblist(*par[:2],n)
    den=(w*y)**n*D
    z=defaultdict(int)
    for m,tab in enumerate(data):
        row=[v*((w*y)**(n-m)) for v in t[m]]
        for k,x in tab.items():
            for j,r in enumerate(row):
                z[k+(j<<20)]+=r*x
    return low(z,den).prune(keep(4))
def line(c,d,dim):
    return C.rat(c.numerator,c.denominator)+C.mon(1<<(20-10*dim)).scale(d.numerator,d.denominator)
def axes(par):
    return [line(par[2*i],par[2*i+1],i) for i in range(3)]
def coords(l,r,a=F(0),b=F(1,3),e=F(0),f=F(1,2)):
    return tuple(F(z,2) for pair in ((l+r,r-l),(a+b,b-a),(e+f,f-e)) for z in pair)

def liftlib():
    lib=ct.CDLL(str(Path(__file__).with_name("cert.so")))
    f=lib.lift;f.restype=ct.c_void_p
    f.argtypes=[ct.c_char_p,ct.c_size_t]+[ct.c_int]*5+[ct.POINTER(ct.c_size_t),ct.POINTER(ct.c_uint64)]
    return f
fn=liftlib()
def rec(k,x,n):
    assert 0<=k<1024 and abs(x)<1<<319
    return struct.pack('<II',k|((x<0)<<31),n)+abs(x).to_bytes(40,'little')
def rrows(row):
    z=[(i,x) for i,x in enumerate(row) if abs(x)>=256]
    if not z:return (0,b"",0)
    z.sort(key=lambda t:abs(t[1]),reverse=True)
    return (len(z),b"".join(rec(i,x,len(z)) for i,x in z),max(t[0] for t in z)+1)
def powerlines(c,d):
    a,b,p=affine(c,d);assert a>=0 and a+abs(b)>0
    q=2*(8*a+9*abs(b))
    h=1
    v=[1]
    pw=[K]
    while True:
        t=[(x*pk)//(h<<(3*i)) for i,(pk,x) in enumerate(zip(pw,v))]
        yield rrows(t)
        if b:
            w=[0]*(len(v)+1)
            for i,x in enumerate(v):
                w[i]+=16*a*x;w[i+1]+=8*b*x;w[abs(i-1)]+=8*b*x
            pw.append(pw[-1]*9);v=w;h*=q
        else:assert v==[1]
def rank(arr,ax,pr=True):
    # input rational generating rows approximated to 2^-400 absolute at n<=N
    hi=F(1)
    for c,d in ax:hi*=c+rho*abs(d)
    tailrule(hi,220)
    s=Q
    w=[powerlines(c,d) for c,d in ax]
    raw=[];sz=[0]*3
    for m in range(N+1):
        cs=[(v[m]*s)>>(2*gap-J) for v in arr]
        assert max(map(abs,cs))<=K*1024
        g=rrows(cs)
        s=s*hi.numerator//hi.denominator
        if not g[0]:
            raw.append(None)
            continue
        raw.append(g)
    while raw and not raw[-1]:raw.pop()
    assert len(raw)<=1024
    buf=[]
    work=0
    for m,g in enumerate(raw):
        a,b,c=(next(v) for v in w)
        if not g or min(a[0],b[0],c[0])==0:
            buf.append(rec(0,0,0));continue
        for i,v in enumerate([a,b,c]):sz[i]=max(sz[i],v[2])
        buf.append(rec(a[0],0,0)+a[1]+b[1]+c[1]+g[1])
        work+=a[0]*b[0]*c[0]*g[0]
    n=ct.c_size_t();cnt=ct.c_uint64()
    block=b''.join(buf)
    q=fn(block,len(block),*sz,len(arr),len(raw),ct.byref(n),ct.byref(cnt))
    o=ct.string_at(q,48*n.value)
    out=[{} for s in arr];er=[0 for s in arr]
    pw=[9**i for i in range(sum(sz)+1)]
    for k,i,v in struct.iter_unpack('<II40s',o):
        h=sum(unpack(k))
        p=(int.from_bytes(v,'little',signed=True)<<(3*h))//pw[h]
        er[i]+=weight(k,4)
        if p:out[i][k]=p
    # aggregate rounding and truncation in order-4 norm. K times 2^-180.
    return [C(v,(K>>180)+e).prune(keep(4)) for v,e in zip(out,er)]
def xy(c,d):return (1-c,-d)
def offax(par,i):
    a=par[:2];b=par[2:4];c=par[4:6]
    return (a,b,(F(1),F(0))) if i==0 else (a,xy(*b),c if i==1 else xy(*c))
def centerax(par):return ((F(0),-par[1]/par[0]),(F(1),F(0)),(F(1),F(0)))

C0=C.mon(0)
I=range(3)
nmax=0
def monomial(m):
    row=[0]*(N+1)
    addrec(row,0,Q,m,0,F(0))
    return row
def linpow(m):
    v=Q*m//D;row=[]
    for n in range(N+1):
        row.append(v); v=(v*((n+1)*D-m))//((n+2)*D)
    return row
def other():
    # L, eta, b*L, beta, inverse(1-y)
    l=linpow(9*D//4)
    h=linpow(-5*D//4)
    eta=[(4*((Q if i==0 else 0)-u))//9 for i,u in enumerate(h)]
    b=monomial(5*D//4)
    out=[];v=0
    for i,w in enumerate(b):
        out.append((9*w+10*v)//4);v+=l[i]
    return [l,eta,out,monomial(9*D//4),[Q]*(N+1)]
def amp(par,S):
    a=9*D//4
    u=Rad(par[0]).pow(a)
    arr=[u*v//Q for v in monomial(a)]
    return rank([arr],centerax(par),False)[0]
def angular(triple,coeff):
    a,b,c=triple
    B=3*(a*b+b*c+a*c);T=27*a*b*c
    d={(u,v):f for (u,v,*x),f in zip(basis,coeff)}
    h=None
    for l in range(3,-1,-1):
        e=None
        for k in range((10-3*l)//2,-1,-1):
            e=d[k,l] if e is None else d[k,l]+e*B
        h=e if h is None else e+T*h
    return h
@lru_cache(None)
def offall():
    return off()+other()
def geom(par,pr=True):
    s,u,v=axes(par)
    z=[u,(1-u)*v,(1-u)*(1-v)]
    y=[s*b for b in z];Y=[1-s,*y]
    p=base(par)
    P=amp(par,s)
    central=center(par[0])
    for h,row in zip([3,10],central):
        p=p+(Y[0]**h)*angular(z,rank(row,centerax(par),False))
    oth=[]
    for i in I:
        tab=rank(offall(),offax(par,i),pr)
        p=p+angular([Y[j] for j in range(4) if j!=(i+1)],tab[:L])
        oth.append(tab[L:])
        del tab
    l,eta,bL,beta,iy=zip(*oth)
    n=isqrt(isqrt(3*(K**4)))
    fac=C.mon(0,9*n,9)
    for f in beta:
        fac=fac*f
    V=fac*p
    return (s,u,v,z,y,l,eta,bL,iy,P,V)

def inv2(x,pr=False):
    # Newton squares roughly number of good bits at each step
    d=x.d;m=x.z.get(0,0);H=x.norm0()
    assert m>x.e
    y=C.rat(K,m,d) if H*3<5*m else C.rat(3*K,2*H,d)
    cap=keep(d);b=x.core()
    best=None
    for j in range(24):
        p=min(cap,30 if j==0 else max(30,good+36))
        defect=1-b.mul(y,p)
        good=J-defect.norm.bit_length()
        if p==cap:
            t=defect.norm+ceil(x.e*y.norm,K)
            if t<K//2 and (best is None or t<best[0]):best=(t,y)
            if best and (t>=best[0]*2 or good>=cap-37 or j>=12):
                t,y=best
                return C(y.z,ceil(y.norm*t,K-t),d)
        # use high enough accuracy in both products to make the new defect quadratic
        pp=min(cap,max(35,good*2+32))
        if pp>p+3:
            defect=1-b.mul(y,pp)
        y=(y+y.mul(defect.core(),pp)).core().prune(pp).core()
        assert y.norm<K<<30
    if best:
        t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
    raise AssertionError('reciprocal failure')
def divfrac(v,t):
    return v.scale(t.denominator,t.numerator)
def deltafunc(par,s,u,v):
    ss=divfrac(s,par[1]);uu=divfrac(u,par[3]); vv=divfrac(v,par[5])
    iu=inv2(1-u)
    def all3(a):
        aa,bb,cc=[a.diff(i) for i in I]
        bg=ss*aa-uu*bb
        b1=bg+divfrac(bb,par[3])
        t=iu*cc
        b3=bg-vv*t
        b2=b3+divfrac(t,par[5])
        return (b1,b2,b3)
    return all3
def minor(M,i,j):
    k=(i+1)%3;l=(i+2)%3
    r=(j+1)%3;o=(j+2)%3
    return M[k][r]*M[l][o]-M[k][o]*M[l][r]
def dyn(par,inputs,pr=True):
    s,u,v,z,y,l,eta,bL,iy,P,V=inputs
    delta=deltafunc(par,s,u,v)
    gi=[h+V.degree(3).scale(9,4) for h in delta(V)]
    gij=[[d+h.degree(2).scale(5,4) for d in delta(h)] for h in gi]
    deg=lambda x,d:x.degree(d).prune(keep(d))
    P=deg(P,2)
    g=1+P*deg(V,2)
    zeta=[z[i]*deg(eta[i],2) for i in I]
    bar=1-P+(P*sum(zeta,C())).scale(9,4)
    invbar=inv2(bar)
    invD2=inv2(1-P)
    G=(g-2*P*sum((zeta[i]*deg(gi[i],2) for i in I),C()))*invbar
    c2=(P*invD2).scale(81,64)+C.rat(45,32)
    def pull(x,h,xi):
        a=xi.scale(9,8)
        b=c2.degree(xi.d)*xi
        o=[]
        for i in I:
            e=2*bL[i]*(x[i].degree(xi.d)+a)
            row=[]
            for j in I:
                v0=4*(l[i]*z[j])*(h[i][j]+b)
                row.append(e+v0 if i==j else v0)
            o.append(row)
        return o
    M=pull(gi,gij,G)
    co=[[minor(M,i,j) for j in I] for i in I]
    det=sum((M[0][j]*co[0][j] for j in I),C())
    idet=inv2(deg(det,1),pr=pr)
    e0=C.rat(-3,1,1)+(P.degree(1)*invD2.degree(1)).scale(9,5)
    invg=inv2(deg(g,1))
    db=delta(bar);dd=delta(det)
    w=[e0-3*(P.degree(1)*deg(gi[i],1))*invg-(dd[i]*idet).scale(4,5)+(db[i]*invbar.degree(1)).scale(8,5)-2*(s*iy[i]).degree(1) for i in I]
    ww=[[v0-w[i].degree(0)+deg(w[i],0)*deg(w[j],0) for j,v0 in enumerate(delta(w[i]))] for i in I]
    mult=deg(P*invbar,0)*(1-2*sum((deg(zeta[i],0)*deg(w[i],0) for i in I),C()))
    nn=pull(w,ww,mult)
    tr=sum((deg(co[i][j],0)*nn[i][j] for i in I for j in I),C())
    Z=3*P.degree(0)-(g.degree(0)*tr*idet.degree(0)).scale(1,5)
    return Z,g,gi,gij,M,det,invbar

PAR=[coords(F(1,1<<(24-2*i)),F(1,1<<(22-2*i))) for i in range(10)]
PAR +=[coords(F(1,16),F(1,4)),coords(F(1,4),F(1,2))]
PAR +=[coords(F(i,16),F(i+1,16) if i<11 else F(49,64),F(0),F(1,3),max(F(0),F((i-8)*4-1,32)),F(1,2)) for i in range(8,12)]

import numpy as np
from itertools import product
from math import gcd
from functools import reduce
# Integer tensor Bernstein arrays with common scalar error
unit=1<<26
@lru_cache(None)
def convert(n):
    v=np.zeros((n+1,n+1),dtype=object)
    d=lcm(*(comb(n,j) for j in range(n+1)))
    for i in range(n+1):
        for j in range(n+1):
            v[j,i]=(d//comb(n,j))*sum((-1)**(i-l)*comb(2*i,2*l)*comb(n-i,j-l) for l in range(max(j-n+i,0),min(j,i)+1))
    return v,d
def toBern(v,p=22):
    a=v.degree(0).prune(p)
    shape=[1+max((unpack(k)[j] for k in a.z),default=0) for j in range(3)]
    y=np.zeros(shape,dtype=object)
    den=K
    for k,u in a.z.items():y[unpack(k)]=u
    for i,n in enumerate(shape):
        mat,mden=convert(n-1)
        den*=mden
        y=np.swapaxes(y,i,-1)
        y=np.swapaxes(y@mat.T,i,-1)
    peak=max(abs(y.min()),abs(y.max()))*unit//den
    assert peak<1<<45
    z=((y*unit)//den).astype(np.int64)
    e=ceil(a.e*unit,K)+1
    return z,e
@lru_cache(None)
def midpoint(n):
    assert 0<=n<=62
    T=np.zeros((n+1,n+1),dtype=np.int64)
    for i in range(n+1):
        for j in range(i+1):
            T[i,j]=comb(i,j)<<(n-i)
    return T
def halve(be,axis):
    a,e=be
    u=np.swapaxes(a,axis,-1)
    n=u.shape[-1]-1
    if n==0:return be,be
    assert max(abs(int(a.min())),abs(int(a.max())))<<n < 1<<62
    L=midpoint(n)
    return (np.swapaxes((u@L.T)>>n,axis,-1),e+1),(np.swapaxes((u@L[::-1,::-1].T)>>n,axis,-1),e+1)
def rng(be):
    a,e=be
    return F(int(a.min())-e,unit),F(int(a.max())+e,unit)
def child(cx,axis,side):
    a=list(cx)
    a[2*axis+1]/=2
    a[2*axis]+=side*a[2*axis+1]
    return tuple(a)
def halves(fields,j):return list(zip(*(halve(v,j) for v in fields)))
def split(fields,cx,parts):
    if not parts:yield cx,list(map(rng,fields));return
    for side,u in zip((-1,1),halves(fields,parts[0])):
        yield from split(u,child(cx,parts[0],side),parts[1:])
def ceilroot_frac(a,k=2,b=10**9):
    # monotone nonnegative algebraic power enclosed using integers
    assert a>=0
    z=ceil(a.numerator*(b**k),a.denominator)
    if not z:return F(0)
    if k==2:t=isqrt(z)
    else:
        t=1<<ceil(z.bit_length(),k)
        while True:
            g=((k-1)*t+z//(t**(k-1)))//k
            if g>=t:break
            t=g
    assert t**k<=z<(t+1)**k
    return F(t+int(t**k!=z),b)
def floorroot_frac(a,k=2,b=10**9):
    return max(F(0),ceilroot_frac(a,k,b)-F(1,b))
def high(a,u=unit):return F(ceil(a.numerator*u,a.denominator),u)
def lowb(a,u=unit):return F((a.numerator*u)//a.denominator,u)
LAMBDA=F(9,4)
def keep0(q,p=40):return q.degree(0).prune(p)
def data_for_area(inp,out):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    eta=[keep0(t) for t in eta]
    sf=keep0(P)
    LL=sum((z[i]*keep0(l[i]) for i in I),C())
    A=1-sf+(sf*sum((z[i]*eta[i] for i in I),C())).scale(9,4)
    B=sum((z[i]*(C.rat(4,9)*(1-y[i])+eta[i]*y[i])*sum((keep0(M[i][j])*eta[j] for j in I),C()) for i in I),C())
    return LL,sf,keep0(g),A,B,keep0(det)
def limits(cx,q):
    (lm,lp),(pm,pp),(gm,gp),(am,ap),(bm,bp),(dm,dp)=q
    assert 1>pp and min(lm,gm,am,bm,dm)>0
    # r=max product (1-y_i)
    r=high((1-(cx[0]-cx[1])/3)**3)
    k40=(1-pm)**91*LAMBDA**24*r**10*gp**60*bp**40/(lm**75*am**72*dm**4)
    w20=lp**75*dp**8*ap**4*LAMBDA**12/((1-pp)**17*gm**160)
    return k40,w20
def area_bounds(inp,out,par,parts=(0,0,0,0,1,1,2,2),pr=False):
    a=data_for_area(inp,out)
    fields=[toBern(v,23) for v in a]
    M=F(0);W=F(0);dmin=F(10**6);vmax=F(0)
    for cx,q in split(fields,par,parts):
        t,w=limits(cx,q)
        dmin=min(dmin,q[-1][0])
        M=max(M,t);W=max(W,w)
        vmax=max(vmax,q[2][1])
    return ceilroot_frac(M,40,10000),high(ceilroot_frac(W,20,10**5)*F(68,100)**3,1000),dmin,vmax
def integrated(Z,a,b):
    # uniform U,V masses, s over full slab
    z=Z.degree(0).prune(79)
    sq=z.mul(z,149)
    def moment(j):
        if j%2:return F(0)
        return F(1,1-j*j)
    def s(j):
        return a*moment(j)+b*(moment(j+1)+moment(abs(j-1)))/2
    m=max((max(unpack(i)) for i in sq.z),default=0)
    dy=lcm(*(4*i*i-1 for i in range(m+1)))
    ds=lcm(*(s(i).denominator for i in range(m+1)))
    Ls=[int(ds*s(i)) for i in range(m+1)]
    Ly=[dy//(1-4*i*i) for i in range(m+1)]
    t=sum(c*Ls[j]*Ly[k]*Ly[l] for idx,c in sq.z.items() for j,k,l in [unpack(idx)])
    val=F(t,ds*dy**2*K)+a*F(sq.e,K)
    assert val>=0
    return val,F(sq.e,K),len(sq.z)
def per(n,inp,out,pr=False):
    par=PAR[n]
    m,w,d,v=area_bounds(inp,out,par,pr=pr)
    Z=out[0]
    val,er,l=integrated(Z,*par[:2])
    s0,s1=par[0]-par[1],par[0]+par[1]
    # W <= 48 w * smax^.25 * delta_s *4sqrt(du dv/(1-vmax)) * val
    ang=ceilroot_frac(4*par[3]*par[5]/(1-par[4]-par[5]))
    W=48*w*ceilroot_frac(s1,4)*(s1-s0)*4*ang*val
    z=F(Z.norm0(),K)
    rmax=F(3,2)/floorroot_frac(1-ceilroot_frac(s1**9,4))
    zmax=ceilroot_frac(rmax**9)*z
    assert zmax<F(2,10**11)
    return m,W,zmax

def restrict(x,b=60):return x.degree(0).prune(b)
def powone(x,a,b):
    # q<=3/4 and r<=3/4 after preamble. return 4 times first term.
    assert 4*x.norm<=3*K
    h=t=C.rat(1,1,0)
    for j in range(250):
        u=(t*x).scale(a-j*b,b*(j+1))
        if u.norm<(K>>49) and 4*abs(a-j*b)*x.norm <= 3*b*(j+1)*K:
            return C(h.z,h.e+4*u.norm,0)
        t=u;h=h+t
    raise AssertionError
def normpole():
    N0=3*sum(v*((j==0)+(i==0)*(-1)**n) for i,j,n,v in raw['jac'])
    fac=C.mon(0,9*isqrt(isqrt(3*(K**4))),9,0)
    ab=(C.rat(1,2,0)+fac.scale(N0,D)).scale(9,2)
    assert 2*K<ab.z[0]<3*K
    return inv2(ab).scale(4,9)
def metric(inp,out,ret=False):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    # scale all J derivatives to order zero low precision
    g,invbar,P=map(restrict,[g,invbar,P])
    gi=list(map(restrict,gi))
    gij=[list(map(restrict,r)) for r in gij]
    l,eta,bL,iy=[list(map(restrict,x)) for x in (l,eta,bL,iy)]
    Y=[f.scale(4,9) for f in l]
    ybar=sum((z[i]*Y[i] for i in I),C())
    h=[(1-y[i]*l[i])*iy[i] for i in I]
    G=(g-2*P*sum((z[i]*eta[i]*gi[i] for i in I),C()))*invbar
    id2=powone(-P,-1,1)
    tau=(P*id2).scale(9,4)
    d2=(P*id2).scale(81,64)+C.rat(45,32)
    c=normpole()
    shift=G*d2
    t=powone(-P,-7,4)*powone(ybar-1,1,4)
    top=t*ybar
    base=(top*tau).scale(7,2)
    d=[];Q=[]
    for i in I:
        d.append(2*bL[i]*(gi[i]+G.scale(9,8))*c-top*(h[i]**2))
        Q.append([])
        for j in I:
            v0=(t*h[i]*h[j]).scale(5,2)+base*(h[i]+h[j]+tau*ybar)
            Q[-1].append(4*l[i]*(gij[i][j]+shift)*c-Y[i]*v0)
    if ret:
        return (d,Q),([top*(h[i]**2) for i in I],
                [[Y[i]*((t*h[i]*h[j]).scale(5,2)+base*(h[i]+h[j]+tau*ybar)) for j in I] for i in I])
    return d,Q
def sqbound(p):
    # p positive rational. p^{3/4} lower bound
    return floorroot_frac(p**3,4,10**18)

def minors(n,inp,out,q=24,parts=(0,0,1,1,2,2)):
    par=PAR[n]
    s,u,v,z,*_=inp
    (d,m),(d0,m0)=metric(inp,out,True)
    y=sqbound(par[0]*F(149,100)**2)*F(3,4)
    h=par[1]/par[0]
    t=powone(C.mon(1<<20,d=0).scale(h.numerator,h.denominator),-3,4)
    scale=t.scale(y.denominator,y.numerator)
    def cut(f):return f.degree(0).prune(44)
    def both(side):
        a=[]
        for i in I:
            row=[]
            for j in I:
                v=cut(m0[i][j])+side*cut(scale*m[i][j])
                diag=(cut(d0[i])+side*cut(scale*d[i])) if i==j else 0
                row.append(cut(diag+v*z[j]))
            a.append(row)
        f=[a[0][0],minor(a,2,2),sum((a[0][j]*minor(a,0,j) for j in I),C())]
        lows=[]
        for y in f:
            b=toBern(y,q)
            lows.append(min(r[0][0] for _,r in split([b],par,parts)))
        return min(lows)
    return min(both(1),both(-1))

def endterm(out,par):
    z=F(out[0].norm0(),K)
    s0,s1=par[0]-par[1],par[0]+par[1]
    # full angular dg weighted by Z. R_0=2/25.
    coef=F(2,25)*F(18,5)*F(151,100)**5*F(103,100)**2*4*F(22,7)
    t=coef*z*z*(1/floorroot_frac(s0,2,10**18)-1/ceilroot_frac(s1,2,10**18))
    return t

from itertools import combinations_with_replacement as cwr
from math import factorial

def parity(o):
    return tuple(o.count(i)%2 for i in I)
def lowmode():
    global EXTRA, LEVELS
    EXTRA=0
    LEVELS=(55,75,94,105,114)
def recjet(par,inp,out,pr=True):
    lowmode()
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    Z,g,gi,gij,M,det,invbar=out
    def r(a,k=2):return a.degree(k).prune(keep(k))
    g,P,ib=map(r,[g,P,invbar])
    gg=list(map(r,gi))
    l=list(map(r,l))
    eta=list(map(r,eta))
    bL=list(map(r,bL))
    iy=list(map(r,iy))
    iL=[inv2(a) for a in l]
    ze=[z[i]*eta[i] for i in I]
    G=(g-2*P*sum((ze[i]*gg[i] for i in I),C()))*ib
    T1=[2*(x+G.scale(9,8)) for x in gg]
    id2=inv2(1-P)
    tau=(P*id2).scale(9,4)
    shp=G*((P*id2).scale(81,64)+C.rat(45,32))
    alpha=(P*ib).scale(9,4)
    Q=[[4*(r(gij[i][j])+shp) for j in I] for i in I]
    d=[bL[i]*iL[i]*T1[i] for i in I]
    m=[d[i]*eta[i]+sum((Q[i][j]*ze[j] for j in I),C()) for i in I]
    value=(alpha**2)*sum((m[i]*ze[i] for i in I),C())
    h=[alpha*mi for mi in m]
    B={}
    for i,j in cwr(I,2):
        sc=Q[i][j]-h[i]-h[j]+value
        B[i,j]=(d[i]+z[i]*sc if i==j else sc)
    delta=deltafunc(par,s,u,v)
    sc=[delta(l[i])[i]*iL[i]+(s*iy[i]).scale(5,2) for i in I]
    def up(T,order):
        n=3-order
        ans={}
        for idx,f in T.items():
            eps=parity(idx)
            g=delta(f)
            u=r(f,n)
            adj=C.rat(9-2*order-2*sum(eps),2,n)-(order-1)*r(tau,n)
            h=[2*g[i]+(adj+idx.count(i)*r(sc[i],n))*u for i in I]
            t=r(alpha,n)*sum((r(eta[l],n)*(eps[l]*u+z[l]*h[l]) for l in I),C())
            for i in range(idx[-1],3):
                ans[(*idx,i)]=eps[i]*u+(z[i] if eps[i] else 1)*(h[i]-t)
        return ans
    T=up(B,2)
    R=up(T,3)
    return T1,B,T,R
def briefgeo(inp,jets):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    f=lambda h:h.degree(0).prune(49)
    # D_i^{-2}, radial U^2 D0^2; g pressure factor.
    Ltot=sum((z[i]*f(l[i]) for i in I),C())
    H=[f(eta[i])*(C.rat(4,9)*(1-y[i])+f(eta[i])*y[i]) for i in I]
    d=sum((z[i]*H[i]*f(T1[i])**2 for i in I),C())
    a=sum((H[i]*f(B[i,i]) for i in I),C())
    b=sum((H[i]*H[j]*(f(B[i,i])*f(B[j,j])-z[i]*z[j]*f(B[i,j])**2) for i,j in ((0,1),(0,2),(1,2))),C())
    return Ltot,d,a,b
def contract(inp,jets,pr=True):
    lowmode()
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    r=lambda h:h.degree(0).prune(keep(0))
    def add(a,b):return tuple(sorted(a+b))
    def pair(a,A,b,B):
        v=A*B
        for i in I:
            if a.count(i)%2 and b.count(i)%2:v=v*z[i]
        return v
    def times(a,b):
        x=tuple(sorted(a))
        y=tuple(sorted(b))
        return pair(x,mat[x],y,mat[y])
    mat={k:r(f).scale(4,9) for k,f in B.items()}
    co={}
    for i,j in cwr(I,2):
        a,b=(i+1)%3,(i+2)%3
        c,d=(j+1)%3,(j+2)%3
        co[i,j]=times((a,c),(b,d))-times((a,d),(b,c))
    det=sum((pair((0,j),mat[0,j],(0,j),co[0,j]) for j in I),C())
    ans=[det]
    for j,Tj in zip([3,4],[T,R]):
        v={((),k):r(h).scale(4,9) for k,h in Tj.items()}
        for p in range(j):
            w={}
            for a in cwr(I,p+1):
                for b in cwr(I,j-p-1):
                    t=a[-1]
                    w[a,b]=sum((pair((i,t),co[tuple(sorted((i,t)))],a[:-1]+b+(i,),v[a[:-1],add((i,),b)]) for i in I),C())
            v=w
        temp=C()
        for k,f in Tj.items():
            k_mult=factorial(j)
            for i in I:k_mult//=factorial(k.count(i))
            temp=temp+k_mult*pair(k,r(f).scale(4,9),k,v[k,()])
        h=temp.scale(4**(j-2),9**(j-2))
        ans.append(h)
    return ans

from collections import Counter
TBL=[
 ('0','.15','.008','.3','7','50','.8','.00003','.9'),
 ('.15','.55','.006','.3','7.5','60','1','.02','1.1'),
 ('.55','1','.003','.21','9','83','1.5','.15','1.3'),
 ('1','1.34','.001','.08','15','222','2.4','.32','1.3'),
 ('1.34','1.75','.0005','.029','32','1040','2.1','.45','1.3')]
TBL=[tuple(map(F,row)) for row in TBL]
def fourth(y,p):
    c=y.z[0]
    h=y.scale(K,c)-1
    assert 4*h.norm<=3*K
    q=F(c,K)**p
    a=ceilroot_frac(q,4,K)
    b=a*K;assert b.denominator==1
    return C.mon(0,b.numerator,2,0)*powone(h,p,4)
def props(inp,out,jets,planes,pr=True):
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    T1,B,T,R=jets
    det,A3,A4=planes
    LL,g2,A,B0=briefgeo(inp,jets)
    r=lambda h:h.degree(0).prune(49)
    H=[r(eta[i])*(C.rat(4,9)*(1-y[i])+r(eta[i])*y[i]) for i in I]
    e3=det*H[0]*H[1]*H[2]
    e3=e3.scale(729,64)
    g=r(out[1]);p=r(P)
    u=1-p
    lam=fourth(LL,5)*fourth(u,-7)
    ords=lam**2
    cube=ords*lam
    scales=[B0*lam,A*ords,lam*A]
    def power(h,j,F):
        c=h**j
        return F.scale(c.numerator,c.denominator)
    out0={'L':LL,'g²':g2,'p':p,'g':g,'lam':lam,'e3':e3,'det':det,'A3':A3,'A4':A4}
    for lo,hi,ell,h,c,d,gg,w,V in TBL:
        out0[(h,0)]=A-3*power(h,1,lam)
        out0[(h,1)]=B0-2*power(h,1,scales[2])+3*power(h,2,ords)
        out0[(h,2)]=e3-power(h,1,scales[0])+power(h,2,scales[1])-power(h,3,cube)
    return out0
def scalebern(v,p=22):
    d=max(0,v.norm.bit_length()-J)
    h=v.scale(1,1<<d)
    a=toBern(h,p)
    return [a,d]
def getbounds(fields):
    z={}
    for k,(b,d) in fields.items():
        a,e=b
        z[k]=(F((int(a.min())-e)<<d,unit),F((int(a.max())+e)<<d,unit))
    return z
def local(cx,z):
    slo,shi=cx[0]-cx[1],cx[0]+cx[1]
    u0,u1=cx[2]-cx[3],cx[2]+cx[3]
    v0,v1=cx[4]-cx[5],cx[4]+cx[5]
    if v1*(1-u0)<u0:return None
    if slo*(1+(1-u1)*(1-v1))>1+F(1,64):return None
    lm,lp=z['L'];gm,gp=z['g'];pm,pp=z['p'];am,ap=z['lam']
    assert min(lm,gm,1-pp,am)>0
    r2lo=slo*lm/(1-pm)
    r2hi=shi*lp/(1-pp)
    emin,emax=z['e3']
    dmin=z['det'][0]
    q2=gp**2/(1-pp)
    for row,(lo,hi,ell,h,c,d,G,w,V) in enumerate(TBL):
        delta=ell/floorroot_frac(h)
        if r2lo>(hi*(1+delta))**2 or r2hi<(lo*(1-delta))**2:continue
        if r2lo<=hi**2 and r2hi>=lo**2 and slo*(1+(1-u1)*(1-v1))<=1:
            for i in range(3):
                if z[h,i][0]<=0:return (row,'h%d'%i,z[h,i][0])
            if row==0 and emax>F(28,100)*am**3:return row,'det',emax/am**3
            if (q2**5*emax)**3>V**20*am**9:return row,'V',(q2**5*emax/am**3)**3/V**20
        if q2*(1-w)**2>1:return row,'w',q2*(1-w)**2
        grad=ceilroot_frac(shi**7)*(1-pm)*z['g²'][1]/gm**2/(G**2*h*hi**7)
        if grad>1:return row,'G',grad
        if dmin<=0:return row,'detB',dmin
        n3=lp*ap*z['A3'][1]/(dmin**3*c**2)
        n4=(lp*ap)**2*z['A4'][1]/(dmin**4*d**2)
        if n3>1:return row,'C3',n3
        if n4>1:return row,'C4',n4
    return None
def checkpanel(n,inp,out,k=14,pr=False):
    par=PAR[n]
    jets=recjet(par,inp,out,pr)
    ans=contract(inp,jets,pr)
    f=props(inp,out,jets,ans,pr)
    b={t:scalebern(f[t],23) for t in f}
    c=Counter(); bad=[]
    def visit(cx,b0,depth):
        z=getbounds(b0)
        t=local(cx,z)
        if t==None:
            c['pass']+=1
            return
        c[t[:2]]+=1
        assert depth<k,(cx,t)
        j=[0,0,1,2,0,2,1,0,2,1][depth%10]
        childb=[{},{}]
        for name,(u,d) in b0.items():
            l0,r0=halve(u,j)
            childb[0][name]=(l0,d)
            childb[1][name]=(r0,d)
        for i in range(2):
            visit(child(cx,j,2*i-1),childb[i],depth+1)
    visit(par,b,0)
    return c['pass']

def upnum(x,scale):
    return ceil(x.numerator*scale,x.denominator)
def main():
    global LEVELS, EXTRA
    original=(LEVELS,EXTRA)
    KM=F(2)
    WS=F(0)
    error=F(2,10**11)
    ends=F(0)
    for n,p in enumerate(PAR):
        LEVELS,EXTRA=original
        inp=geom(p)
        out=dyn(p,inp)
        mk,W,zmax=per(n,inp,out)
        s0=p[0]-p[1]
        q0=32*F(22,7)/F(9,2)
        term=4*ceilroot_frac(q0*W/floorroot_frac((F(3,2)*s0)**9,4,10**35),2,10**30)
        KM=max(KM,mk)
        WS+=W
        error+=term
        if n<8:
            lower=minors(n,inp,out)
            assert lower>F(6,100)
            ends+=endterm(out,p)
        cells=checkpanel(n,inp,out)
        print(n,cells,upnum(mk,10**4),upnum(zmax,10**15),
              upnum(W,10**28),upnum(term,10**14),flush=True)
    wt=ceilroot_frac(ends,2,10**26)+F(8,10**12)
    root=ceilroot_frac(WS,2,10**27)
    weak=F(1,10**15)+KM*root*F(16,45)
    assert KM<=F(3021,1000) and root<F(717,10**15)
    assert weak<F(772,10**15) and error<F(485,10**12) and wt<F(15,10**12)
    print("verified",*(upnum(x,10**16) for x in (wt,root,weak,error)))
if __name__=="__main__":main()
