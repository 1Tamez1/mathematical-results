# Second, independently written implementation of the axis end bounds.
import json, hashlib, math
from math import comb as C,isqrt
from functools import cache
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
assert __debug__
def sha(b):return hashlib.sha256(b).hexdigest()
raw=Path('trial-gauge.json').read_bytes()
assert sha(raw)=='48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44'
obj=json.loads(raw)
J,A,P=[obj[k] for k in ('jac','angular','poles')]
assert obj['shift']==114 and list(map(len,(J,A,P)))==[1033,14,353]
assert all(type(x)==int for row in J+A+P for x in row)
D=1<<114
K=1<<310
tol=K>>171
# boundary along z=(1,0,0): at the vertex only p=0, l != 0 polar terms remain
assert 42*2==12*7
assert 350*(1000+15)*4096<149*10**7 # microunits, factor 1000
assert 8**2*10<15**2*3
def up(a,b):return (a+b-1)//b
@cache
def L(i):
    if not i:return [1]
    row=[]
    for d in range(2*i+1):
        a,b=divmod((-4)**d*2*i*C(2*i+d,2*d),2*i+d)
        assert not b
        row.append(a)
    assert flip(row)==row
    return row
def flip(row):return [(-1)**k*sum(C(t,k)*row[t] for t in range(k,len(row))) for k in range(len(row))]
def jac(i,j,n):return [(-1)**k*C(n+4*j,n-k)*C(n+4*i+4*j+k,k) for k in range(n+1)]
# expand in b,c,c+d, using actual reflected Jacobi coefficients
groups=defaultdict(Counter)
vertex=0
for i,j,n,val in J:
    assert min(i,j,n)>=0 and n+2*i+2*j<=48
    f=jac(i,j,n)
    rev=flip(f)
    assert rev==[(-1)**n*x for x in jac(j,i,n)]
    for l,r,poly in [(i,j,f),(j,i,rev)]:
        if not r:vertex+=3*val*poly[0]
        for k,x in enumerate(poly):groups[l,r][k]+=val*x
for h,row in enumerate(A):assert len(row)==3+h and min(row[:2])>=0
from fractions import Fraction as Q
vertex=Q(vertex,D)
for m,h,p,r,w,c in P:
    assert 1000*m>=847*D and 0<=h<14 and min(p,r)>=0 and (not r or w>0)
    if not p:
        vertex+=3*Q(c,D**2)*sum(t for t,row in zip(A[h][2:],A) if row[:2]==[0,0])*(Q(w,w+D)**r if r else 1)
tmp=Counter()
for (i,j),poly in groups.items():
    for b,x in enumerate(L(i)):
        part=Counter()
        for k,v in poly.items():
            for d in range(2*i-b+1):part[k+d]+=v*x*(-1)**d*C(2*i-b,d)
        for c,u in enumerate(L(j)):
            for k,v in part.items():tmp[b,c,k+2*j-c]+=u*v
poly=Counter()
for (b,c,k),v in tmp.items():
    if v:
        for d in range(k+1):
            t=b,c+k-d,d
            for l in range(3):poly[t[l:]+t[:l]]+=v*C(k,d)
assert all(poly[b,c,d]==poly[d,c,b] for b,c,d in list(poly))
# Wider encoding. Check every constructed index for safe addition.
U=1<<16
R=U*U
@cache
def weight(k,d):
    m,u=divmod(k,R)
    return (1+up(m,D)+2*(u//U+u%U))**d
class Series:
    def __init__(self,a,e=0,d=4):
        assert e>=0 and 0<=d<=4
        self.a=a;self.e=e;self.d=d
        self.size=e+sum(abs(x)*weight(k,d) for k,x in a.items())
        assert all(k>=0 and max(k%U,k//U%U)<2048 for k in a)
    def pos(self,d):
        assert d<=self.d
        return self.e+sum(abs(x)*weight(k,d) for k,x in self.a.items() if k>=R)
    def __add__(self,b):
        if isinstance(b,int):b=const(b)
        a=Counter(self.a);a.update(b.a)
        return Series({k:v for k,v in a.items() if v},self.e+b.e,min(self.d,b.d))
    __radd__=__add__
    def __neg__(self):return self.rat(-1)
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def rat(self,p,q=1):
        assert q>0
        err=self.e*abs(p);out={}
        for k,x in self.a.items():
            v,r=divmod(x*p,q)
            if v:out[k]=v
            err+=weight(k,self.d)*r
        return Series(out,up(err,q),self.d)
    def __mul__(self,b):
        if isinstance(b,int):return self.rat(b)
        d=min(self.d,b.d)
        err=self.size*b.e+(b.size-b.e)*self.e
        out=defaultdict(int)
        # descend by weighted magnitude, account for entire unused suffix
        def seq(v):return sorted(((weight(k,d)*abs(x),k,x) for k,x in v.a.items()),reverse=True)
        s,t=seq(self),seq(b)
        if len(s)>len(t):s,t=t,s
        limit=tol*K if len(s)*len(t)>=5000 else 0
        total=sum(v for v,k,x in t)
        for u,i,x in s:
            left=total
            for v,j,y in t:
                if u*v<=limit:break
                left-=v
                out[i+j]+=x*y
            err+=left*u
        a={}
        for k,x in out.items():
            v=x//K
            if abs(v)>=tol:a[k]=v; x-=K*v
            err+=abs(x)*weight(k,d)
        return Series(a,up(err,K),d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        if n<2:return self if n else const(1)
        p=self**(n//2);sq=p*p
        return sq*self if n%2 else sq
    def bin(self,p,q=1):
        if p>=0 and not p%q:return (1+self)**(p//q)
        assert 2*self.size<=K and q>0
        acc=term=const(1)
        for k in range(301):
            num=p-k*q;den=q*(k+1)
            ratio=abs(num)*self.size
            rem=up(2*term.size*ratio,K*den)
            if 2*ratio<=K*den and rem<=tol:return Series(acc.a,acc.e+rem,self.d)
            term=(term*self).rat(num,den)
            acc+=term
        raise ArithmeticError
    @cache
    def rec(self):
        c=self.a[0]
        return (self.rat(K,c)-1).bin(-1).rat(K,c)
    def diff(self,i):
        out=Counter();e=self.e*D
        for k,v in self.a.items():
            m,t=divmod(k,R);a,b=divmod(t,U)
            x,r=divmod(v*(m-D*(a+b)),D)
            out[k]+=x;e+=r*weight(k,self.d-1)
            if i==0 and a:out[k-U]+=v*a
            if i==1 and b:out[k-1]+=v*b
        return Series({k:v for k,v in out.items() if v},up(e,D),self.d-1)
def const(v):return Series({0:v*K} if v else {})
@cache
def radial(m):
    # extra guard bits for fractional powers
    h,r=divmod(24*m,D)
    if h>310:return Series({},weight(m*R,4))
    scale=K<<64
    l=u=scale
    lower=upper=scale
    for j in range(1,386):
        a=r if j==1 else (j-1)*D-r
        l=l*a//(2*j*D);u=up(u*a,2*j*D)
        lower-=u;upper-=l
    lo=(lower-u)>>(64+h);hi=up(upper,1<<(64+h))
    return Series({R*m:lo} if lo else {},(hi-lo)*weight(R*m,4))
s=radial(D);t=radial(9*D//4)
z=[Series({U:K}),Series({1:K})];z.append(1-sum(z))
y=[s*v for v in z]
Y=[1-s]+y
v=const(0);tail=0
for (a,b,c),coef in poly.items():
    n=a+b+c
    if n>8:tail+=up(abs(coef)*K*3**c*(1+3*n)**4,D<<24*n)
    elif coef:v+=(y[0]**a*y[1]**b*y[2]**c).rat(coef,D)
v=Series(v.a,v.e+tail)
def pole(i,u):
    a,b,c=z if i==0 else [f*(1-u).rec() for j,f in enumerate(Y) if j!=i]
    E=3*(a*b+b*c+c*a);T=27*a*b*c
    mon=[E**k*T**l for k,l,*_ in A]
    @cache
    def power(m):return (-u).bin(m,D) if i else radial(m)
    @cache
    def den(r,w):
        if not r:return const(1)
        if i:return (-u).rat(D,D+w).bin(-r).rat(w**r,(w+D)**r)
        return s.rat(D,w).bin(-r)
    @cache
    def yp(p):return u**p
    bins=[const(0)]*len(A)
    for m,h,p,r,w,c in P:bins[h]+=(yp(p)*den(r,w)*power(m)).rat(c,D)
    return sum(f*sum(x.rat(co,D) for x,co in zip(mon,row[2:])) for row,f in zip(A,bins))
for i,u in enumerate(Y):v+=pole(i,u)
assert abs(vertex*K-v.a[0])<=v.e
rt=isqrt(isqrt(3*K**4))+1
assert (rt-1)**4<3*K**4<rt**4
fac=Series({0:9*rt},9)
for u in y:fac*=(-u).bin(9,4)
V=v*fac
print('vertex checked, V size',len(V.a))
def root(a,b):return Series({0:isqrt(K*K*a//b)},1)
a=(Series({0:V.a[0]},V.e).rat(2)+1).rat(4,9)*root(2,3)
assert 360634*K<(a.a[0]-a.e)*10**6 and (a.a[0]+a.e)*10**6<360635*K
I=range(3)
def vec(f):return [f(i) for i in I]
def mat(f):return vec(lambda i:vec(lambda j:f(i,j)))
def seriesL(u):
    assert u.size*2<=K
    f=const(9).rat(1,4);total=f
    for j in range(1,26):
        f=(f*u).rat(4*j-9,4*j+4)
        if f.size<=tol:return Series(total.a,total.e+2*f.size)
        total+=f
    raise ArithmeticError
ell=list(map(seriesL,y))
eta=vec(lambda i:ell[i]*(-y[i]).bin(-5,4).rat(4,9))
b=vec(lambda i:eta[i].rec()+(y[i]*(1-y[i]).rec()).rat(5,2))
d=(-t).bin(-1,2).rat(-9,8)
dd=d.rat(5,4)-(t*(-t).bin(-3,2)).rat(81,64)
def dot(f):return sum(z[i]*eta[i]*f[i] for i in I)
a0=(-t).bin(1,2)-2*t*dot([d]*3)
g=1+t*V
gi=vec(lambda i:V.diff(i)+V.rat(9,4))
def pull(f,h,x):
    return vec(lambda i:2*(f[i]-x*d)*b[i]),mat(lambda i,j:4*(h[i][j]-x*dd))
M=pull(gi,mat(lambda i,j:gi[j].diff(i)+gi[j].rat(5,4)),a0.rec()*(g-2*t*dot(gi)))
def mul(left,right):
    l,X=left;r,Y=right
    return vec(lambda i:l[i]*r[i]),mat(lambda i,j:l[i]*Y[i][j]+X[i][j]*r[j]+sum(X[i][k]*z[k]*Y[k][j] for k in I))
sl=[(u.rat(4,9)-1).bin(1,2) for u in ell]
fi=vec(lambda i:sl[i].rat(2,3)*(-y[i]).bin(-5,4))
p=2*t*d*a0.rec()
G=fi,mat(lambda i,j:eta[i]*p*fi[j])
H=mul((fi,list(zip(*G[1]))),mul(M,G))
uu=sum(z[i]*ell[i] for i in I).rat(4,9)-1
n=[f*uu.bin(-1,2) for f in sl]
factor=uu.bin(-5,4)*(-t).bin(7,4)*root(2,3).rat(4,9)*a.rec()
delta=vec(lambda i:factor*H[0][i]-1),mat(lambda i,j:factor*H[1][i][j]-(n[i]*n[j]).rat(5,2))
proj=[const(1)]*3,mat(lambda i,j:(root(2,7)-1)*n[i]*n[j])
def norm(pair,order):
    l,X=pair
    return max(v.pos(order) for v in l)+max(v.pos(order) for row in X for v in row)
dh=norm(delta,2);db=norm(mul(proj,mul(delta,proj)),0)
print('Delta,B',dh,db)
assert dh*10**9<30000*K and db*10**9<2200*K
def sim(pair):
    return mat(lambda i,j:pair[1][i][j]*z[j]+(pair[0][i] if i==j else 0))
m=sim(M)
def cof(i,j):
    k,l=sorted(set(I)-{i});r,h=sorted(set(I)-{j})
    return (-1)**(i+j)*(m[k][r]*m[l][h]-m[l][r]*m[k][h])
co=mat(cof)
det=sum(m[0][i]*co[0][i] for i in I)
def logdiff(u,i):return u.diff(i)*u.rec()
def w1(i):
    extra=logdiff(a0,i)+sum(logdiff(1-u,i).rat(5,4)-logdiff(l,i).rat(1,2) for u,l in zip(y,ell))
    return -3-3*logdiff(g,i)-logdiff(det,i).rat(4,5)+extra.rat(8,5)
w=vec(w1)
N=sim(pull(w,mat(lambda i,j:w[j].diff(i)-w[j]+w[i]*w[j]),t*a0.rec()*(1-2*dot(w))))
Z=3*t-(g*sum(co[i][j]*N[i][j] for i,j in product(I,repeat=2))*det.rec()).rat(1,5)
assert Z.d==0 and Z.pos(0)*10**11<13*K
terms=[(k//R,x) for k,x in Z.a.items() if k and k%R==0 and abs(x)>K>>110]
rest=Z.pos(0)-sum(abs(x) for k,x in terms)
square=0
for i,(k,x) in enumerate(terms):
    for j in range(i+1):
        l,y0=terms[j]
        assert k+l>D//2
        square+=(1+(x*y0*D)//(k+l-D//2))*(1 if i==j else 2)
main=isqrt(square)+1
print('Z,main,rest',Z.pos(0),main,rest)
assert (main+rest)*10**14<3*K
output=['a bracket (millionths) 360634 360635','Delta ceil times 10^9 '+str(up(dh*10**9,K)),'B-I ceil times 10^9 '+str(up(db*10**9,K)),'Z ceil times 10^11 '+str(up(Z.pos(0)*10**11,K)),f'moments {len(terms)} ceil times 10^16 '+' '.join(str(up(f*10**16,K)) for f in [main,rest,main+rest]),'OK']
print(*output,sep='\n')
