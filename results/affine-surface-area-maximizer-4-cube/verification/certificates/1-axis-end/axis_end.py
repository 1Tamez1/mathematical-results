# Bounds for the trial gauge on the axis end 0<s<=2^-24. Python 3, standard library.
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path

if not __debug__: raise RuntimeError("Enable assertions")
D=2**114
B=310
K=1<<B
cut=K>>171
S0=24
width=12
mask=(1<<width)-1
p0=2*width
j1=1<<width
rad=D<<p0
def ceil(a,b):return -((-a)//b)
def unpack(k):return k>>p0,(k>>width)&mask,k&mask
@lru_cache(None)
def wt(k,d):
    a,i,j=unpack(k)
    return (1+ceil(a,D)+2*(i+j))**d
def sqrtint4(z):
    lo=0;hi=K*2
    assert hi**4>=z*K**4
    while hi-lo>1:
        u=(lo+hi)//2
        if u**4<z*K**4:lo=u
        else:hi=u
    return hi
@lru_cache(None)
def powerX(n):
    # Enclose K*2^(-n/D) to within explicit absolute error
    h,z=divmod(n,D)
    if z==0:return K>>h, int(h>B)
    if h>=B:return 0,1
    # (1-1/2)^(z/D)=1-sum(t_j)
    a=K*z//(2*D);b=ceil(K*z,2*D)
    lo=K-b;hi=K-a
    for j in range(1,B+5):
        a=a*(D*j-z)//(2*D*(j+1))
        b=ceil(b*(D*j-z),2*D*(j+1))
        lo-=b;hi-=a
    x=(lo-b)>>h
    return x,ceil(hi,1<<h)-x
class A:
    __slots__=("d","z","e","norm","depth")
    def __init__(self,z=None,e=0,d=4):
        assert 0<=d<=4 and e>=0
        self.d=d; self.z=z or {};self.e=e
        self.norm=sum(wt(k,d)*abs(c) for k,c in self.z.items())+e
        self.depth=max((max((k>>width)&mask,k&mask) for k in self.z),default=0)
    @classmethod
    def mon(cls,k,c=K,e=0,d=4):
        return cls({k:c} if c else {},e*wt(k,d),d)
    @classmethod
    def radial(cls,m):
        x,e=powerX(m*S0)
        return cls.mon(m<<p0,x,e)
    def degree(self,d):
        assert d<=self.d
        return self if d==self.d else A(self.z,self.e,d)
    def __neg__(self):return A({k:-v for k,v in self.z.items()},self.e,self.d)
    def __add__(self,q):
        if type(q) is int:q=A.mon(0,K*q)
        d=min(self.d,q.d)
        if len(self.z)<len(q.z):return q+self
        z=self.z.copy()
        for k,c in q.z.items():
            n=z.get(k,0)+c
            if n:z[k]=n
            elif k in z:del z[k]
        return A(z,self.e+q.e,d)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def scale(self,a,b=1):
        assert type(a) is int and type(b) is int and b>0
        if not a:return A(d=self.d)
        if a==b:return self
        z={};e=self.e*abs(a)
        for k,v in self.z.items():
            n=v*a; w=n//b
            if w:z[k]=w
            e+=(n-w*b)*wt(k,self.d)
        return A(z,ceil(e,b),self.d)
    def __mul__(self,q):
        if type(q) is int:return self.scale(q)
        d=min(self.d,q.d)
        assert self.depth+q.depth<=mask
        if len(self.z)>len(q.z):return q*self
        v=defaultdict(int)
        e=self.e*q.norm+q.e*(self.norm-self.e)
        if len(self.z)*len(q.z)<5000:
            for k,a in self.z.items():
                for j,b in q.z.items():v[k+j]+=a*b
        else:
            # charge all skipped products as errors by submultiplicativity
            h=sorted((abs(b)*wt(j,d),j,b) for j,b in q.z.items())
            sums=[0]
            for m,j,b in h:sums.append(sums[-1]+m)
            vals=[m for m,j,b in h]
            for k,a in self.z.items():
                w=abs(a)*wt(k,d)
                i=bisect_right(vals,(cut*K)//w) if w else len(vals)
                e+=w*sums[i]
                for _,j,b in h[i:]:v[k+j]+=a*b
        z={}
        for k,n in v.items():
            r=n>>B
            if abs(r)<cut:
                e+=abs(n)*wt(k,d)
            else:
                e+=(n-(r<<B))*wt(k,d);z[k]=r
        return A(z,ceil(e,K),d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0:return A.mon(0,d=self.d)
        if n==1:return self
        h=self**(n//2)
        return (h*h)*self if n%2 else h*h
    def pow1(self,a,b=1):
        # (1+self)^(a/b). Convergent binomial with a rigorous geometric tail.
        assert type(a) is int and type(b) is int and b>0
        if a>=0 and a%b==0:return (1+self)**(a//b)
        q=self.norm
        assert q<=K//2
        r=f=A.mon(0,d=self.d)
        for j in range(300):
            v=abs(a-b*j)*q; h=b*(j+1)*K
            if v*2<=h:
                tail=ceil(2*f.norm*v,h)
                if tail<=cut:
                    return A(r.z,r.e+tail,self.d)
            f=(f*self).scale(a-j*b,b*(j+1))
            r=r+f
        raise ArithmeticError
    def inv(self):
        c=self.z.get(0,0)
        assert c>0
        return (self.scale(K,c)-1).pow1(-1).scale(K,c)
    def di(self,i):
        # x=s/S, u=y1/s, v=y2/s, delta_i=s*d/dy_i
        d=self.d-1; assert d>=0
        z=defaultdict(int);e=D*self.e
        for k,v in self.z.items():
            a,b,c=unpack(k)
            h,r=divmod((a-(b+c)*D)*v,D)
            if h:z[k]+=h
            if r:e+=r*wt(k,d)
            if i==0 and b:z[k-j1]+=b*v
            if i==1 and c:z[k-1]+=c*v
        return A({k:v for k,v in z.items() if v},ceil(e,D),d)
    def posnorm(self):
        return sum(abs(v)*wt(k,self.d) for k,v in self.z.items() if k>=1<<p0)+self.e
def unit():return A.mon(0)
s=A.radial(D);t=A.radial(D*9//4)
z0=A.mon(j1);z1=A.mon(1)
z=[z0,z1,1-z0-z1]
y=[s*u for u in z]
Y=[1-s,*y]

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

def test_data(data):
    assert data["shift"]==114
    assert [len(data[k]) for k in ("jac","angular","poles")]==[1033,14,353]
    for i,j,n,v in data["jac"]:
        assert min(i,j,n)>=0 and n+2*i+2*j<=48
        for p in (i,j):
            row=li(p)
            for k,t in enumerate(row):
                assert t*(2*p+k)==(-4)**k*2*p*comb(2*p+k,2*k)
                assert t==sum((-1)**k*comb(l,k)*row[l] for l in range(k,len(row)))
        row=[(-1)**k*comb(n+4*j,n-k)*comb(n+4*(i+j)+k,k) for k in range(n+1)]
        for k in range(n+1):
            assert sum(comb(l,k)*row[l] for l in range(k,n+1))==(-1)**n*comb(n+4*i,n-k)*comb(n+4*(i+j)+k,k)
    for h,row in enumerate(data["angular"]):
        assert len(row)==3+h and min(row[:2])>=0
    for m,h,p,r,w,a in data["poles"]:
        assert m*1000>=847*D and 0<=h<14 and min(p,r)>=0 and (w>0 or r==0)

def basepoly(p,n=8):
    # materialize the low total degrees and enclose the rest
    z=A()
    yp=[[u**m for m in range(n+1)] for u in y]
    tail=0
    for (i,j,k),a in p.items():
        m=i+j+k
        if m<=n:
            z=z+(yp[0][i]*yp[1][j]*yp[2][k]).scale(a,D)
        else:
            tail+=ceil(abs(a)*(3**k)*(1+3*m)**4*K,D<<(m*S0))
    return A(z.z,z.e+tail)
def angles(triple,data):
    a,b,c=triple
    B=3*(a*b+b*c+a*c);C=27*a*b*c
    raw=[(B**row[0])*(C**row[1]) for row in data["angular"]]
    return [sum((v.scale(t,D) for t,v in zip(row[2:],raw)),A()) for row in data["angular"]]
def poles(i,data):
    u=Y[i];b=1-u
    if i==0:ang=angles(z,data)
    else:
        inv=b.inv()
        ang=angles([Y[j]*inv for j in range(4) if j!=i],data)
    @lru_cache(None)
    def ss(m):
        return A.radial(m) if i==0 else (-u).pow1(m,D)
    @lru_cache(None)
    def powers(p):return u**p
    @lru_cache(None)
    def denom(w,r):
        if r==0:return unit()
        if i==0:return b.scale(D,w).pow1(-r)
        return (-u).scale(D,w+D).pow1(-r).scale(w**r,(w+D)**r)
    bins=[A() for v in ang]
    for m,h,p,r,w,a in data['poles']:
        bins[h]=bins[h]+(powers(p)*denom(w,r)*ss(m)).scale(a,D)
    return sum((v*u for v,u in zip(ang,bins)),A())
def phi(data,poly):
    assert data["shift"]==114
    p=basepoly(poly)
    for i in range(4):
        z=poles(i,data)
        p=p+z
    fac=A.mon(0,9*sqrtint4(3),9)
    for u in y:fac=fac*(-u).pow1(9,4)
    V=fac*p
    return V

I=range(3)
def minor(M,i,j):
    k=(i+1)%3;l=(i+2)%3
    r=(j+1)%3;o=(j+2)%3
    return M[k][r]*M[l][o]-M[k][o]*M[l][r]
def scalevals(V):
    qc=1+t*V
    D0=(-t).pow1(1,2)
    a=9*D//4
    Dc=-(-t).pow1(-1,2).scale(9,8)
    D2=Dc.scale(5,4)-(t*(-t).pow1(-3,2)).scale(81,64)
    g=[V.di(i)+V.scale(9,4) for i in I]
    G=[[g[j].di(i)+g[j].scale(5,4) for j in I] for i in I]
    # analytic M(y)=(1-(1-y)^alpha)/y
    def Lser(v):
        q,term=A(),unit().scale(9,4)
        for j in range(25):
            q=q+term
            term=(term*v).scale(4*(j+1)-9,4*(j+2))
            if term.norm<=cut:
                assert v.norm*2<=K
                return A(q.z,q.e+2*term.norm)
        raise ValueError
    L=[Lser(v) for v in y]
    eta=[(L[i]*(-y[i]).pow1(-5,4)).scale(4,9) for i in I]
    b=[eta[i].inv()+(y[i]*(1-y[i]).inv()).scale(5,2) for i in I]
    zero=D0-2*t*sum((z[i]*eta[i]*Dc for i in I),A())
    ib=zero.inv()
    lam=ib*(qc-2*t*sum((z[i]*eta[i]*g[i] for i in I),A()))
    def pull(P,PP,x):
        diag=[(P[i]-x*Dc)*b[i]*2 for i in I]
        M=[[((PP[i][j]-x*D2)*z[j])*4 + (diag[i] if i==j else 0) for j in I] for i in I]
        return M
    M=pull(g,G,lam)
    return qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull
def euler(V):
    qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull=scalevals(V)
    C=[[minor(M,i,j) for j in I] for i in I]
    detM=sum((M[0][i]*C[0][i] for i in I),A())
    iw=detM.inv()
    iwg=qc.inv()
    def wi(i):
        w=-3-3*qc.di(i)*iwg-(detM.di(i)*iw).scale(4,5)
        v=zero.di(i)*ib
        for j in I:
            v=v-((y[j].di(i)*(1-y[j]).inv()).scale(5,4)+(L[j].di(i)*L[j].inv()).scale(1,2))
        return w+v.scale(8,5)
    w=[wi(i) for i in I]
    ww=[[w[j].di(i)-w[j]+w[i]*w[j] for j in I] for i in I]
    mul=t*ib*(1-2*sum((z[i]*eta[i]*w[i] for i in I),A()))
    N=pull(w,ww,mul)
    tr=sum((N[i][j]*C[i][j] for j in I for i in I),A())
    Z=3*t-(qc*tr*iw).scale(1,5)
    return Z,detM,M

def sqrt_ab(a,b):
    v=isqrt(a*K*K//b)
    return A.mon(0,v,1)
def product(A0,B0):
    d,M=A0; e,N=B0
    return ([d[i]*e[i] for i in I],[[d[i]*N[i][j]+M[i][j]*e[j]+sum((M[i][k]*z[k]*N[k][j] for k in I),A()) for j in I] for i in I])
def trans(M0):
    d,M=M0
    return d,list(zip(*M))
def delta(M0,B0,f):
    d,M=M0; e,N=B0
    return ([f*d[i]-e[i] for i in I],[[f*M[i][j]-N[i][j] for j in I] for i in I])
def axisH(V):
    qc,D0,g,G,L,eta,b,zero,ib,lam,M,pull=scalevals(V)
    # normalized target C and A*C
    a=(A.mon(0,V.z[0],V.e)+unit().scale(1,2)).scale(9*16,2*81)*sqrt_ab(2,3)
    im=a.inv()
    Di=-(-t).pow1(-1,2).scale(9,8)
    Dij=Di.scale(5,4)-(t*(-t).pow1(-3,2)).scale(81,64)
    M0=([(g[i]-lam*Di)*b[i]*2 for i in I],[[4*(G[i][j]-lam*Dij) for j in I] for i in I])
    SL=[(v.scale(4,9)-1).pow1(1,2) for v in L]
    FI=[SL[i].scale(2,3)*(-y[i]).pow1(-5,4) for i in I]
    p=t*Di*ib*2
    P0=(FI,[[eta[i]*p*FI[j] for j in I] for i in I])
    # U^2/(9/4)
    UU=sum((z[i]*L[i] for i in I),A()).scale(4,9)
    Ui=(UU-1).pow1(-1,2)
    fac=(UU-1).pow1(-5,4)*(-t).pow1(7,4)*sqrt_ab(2,3).scale(4,9)
    fac=fac*im
    M1=product(trans(P0),product(M0,P0))
    n=[u*Ui for u in SL]
    c=sqrt_ab(2,7)-1
    Href=([unit() for i in I], [[(n[i]*n[j]).scale(5,2) for j in I] for i in I])
    D0=([unit() for i in I], [[c*n[i]*n[j] for j in I] for i in I])
    change=delta(M1,Href,fac)
    B0=product(D0,product(change,D0))
    return a,change,B0
def flatten(m):
    return [*m[0],*[x for row in m[1] for x in row]]

def momrad(V,powcut=110):
    # For the scalar leading part with no angular powers, integrate against x^(-3/2)
    terms=[(k>>p0,v) for k,v in V.z.items() if not (k%(1<<p0)) and k and abs(v)>K>>powcut]
    included=sum(abs(v) for m,v in terms)
    err=V.posnorm()-included
    # floor of contribution per ordered pair incremented by 1
    val=sum((a*b*D)//(m+n-D//2)+1 for m,a in terms for n,b in terms)
    return (len(terms),isqrt(val)+1,err)


def run():
    buf=Path(__file__).with_name("trial-gauge.json").read_bytes()
    assert sha256(buf).hexdigest()=="48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44"
    data=json.loads(buf)
    test_data(data)
    V=phi(data,polynomial(data))
    a,H,B0=axisH(V)
    assert a.z.keys()=={0}
    assert (a.z[0]-a.e)*10**6>360634*K and (a.z[0]+a.e)*10**6<360635*K
    print("a bracket (millionths)",360634,360635)
    for label,P,d,bnd in [("Delta",H,2,30000),("B-I",B0,0,2200)]:
        v=[u.degree(d).posnorm() for u in flatten(P)]
        dsum=max(v[:3])+max(v[3:])
        print(label,"ceil times 10^9",ceil(dsum*10**9,K))
        assert dsum*10**9<bnd*K
    Z=euler(V)[0]
    assert Z.d==0 and Z.posnorm()*10**11<13*K
    print("Z ceil times 10^11",ceil(Z.posnorm()*10**11,K))
    l,n,e=momrad(Z)
    assert (n+e)*10**14<3*K
    print("moments",l,"ceil times 10^16",ceil(n*10**16,K),ceil(e*10**16,K),ceil((n+e)*10**16,K))
    print("OK")

if __name__=="__main__":run()
