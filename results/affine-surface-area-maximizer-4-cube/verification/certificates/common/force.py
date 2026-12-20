# Uniform positivity of the negative second variation form near the trial gauge.
# Uses trial.py and the compiled cert.cc.
import trial
from trial import *
QPREC=54
def choose(n):
    trial.lowmode()
    par=PAR[n]
    inp=geom(par)
    out=dyn(par,inp)
    T1,B,T,R=recjet(par,inp,out)
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    t=[*T1,*[B[i] for i in cwr(I,2)],out[1],out[5]]
    trial.LEVELS=(QPREC,75,94,105,114)
    y=[s,u,v,*z,*l,*eta,P,*[h.degree(0).prune(45) for h in t]]
    return [h.degree(0).prune(QPREC) for h in y]

def const(c=1):return C.rat(F(c).numerator,F(c).denominator,0)
def fr(c,px,py):
    # positive rational raised to px/py
    v=ceilroot_frac(F(c)**px,py,K)
    t=v*K
    assert t.denominator==1
    return C.mon(0,t.numerator,2,0)
def powr(a,m,n):
    if n==1 and m>=0:return a**m
    v=a.z[0]
    assert v>a.e
    d=a.scale(K,v)-1
    assert 20*d.norm<19*K
    # binomial tail. first omitted and all subsequent powers
    ratio=F(d.norm,K)
    x=F(m,n);term=F(1);terms=[const()]
    for i in range(1,600):
        h=(x+1-i)/i
        term*=h
        q=max(ratio,ratio*abs(h))
        if q<1 and (1<<(QPREC-6))*abs(term)*ratio**i<1-q:
            tail=ceil(K*(abs(term)*ratio**i/(1-q)).numerator,(abs(term)*ratio**i/(1-q)).denominator)
            break
        terms.append(term)
    else:raise ValueError
    # blocked Horner
    terms[0]=F(1)
    step=isqrt(len(terms))+1
    pw=[const(),d]
    for j in range(2,step+1):
        pw.append(pw[j//2]*pw[(j+1)//2])
    s=C(d=0)
    for k in range((len(terms)-1)//step,-1,-1):
        if s.norm:s=s*pw[-1]
        for x,h in zip(pw,terms[k*step:(k+1)*step]):
            s=s+x.scale(h.numerator,h.denominator)
    return C(s.z,s.e+tail,0)*fr(F(v,K),m,n)

def vfield(values,pr=True):
    s,u,v=values[:3];z=values[3:6];l=values[6:9];eta=values[9:12]
    P=values[12];d=values[13:16];t=values[16:22];g,det=values[22:]
    assert len(t)==6
    ig=recip(g)
    W=[eta[i]*d[i]*ig for i in I]
    RR=[t[k]*eta[i]*eta[j]*ig for k,(i,j) in enumerate(cwr(I,2))]
    w0=sum((z[i]*W[i] for i in I),C())
    w=1-P*w0
    ii=[recip(a) for a in eta]
    iP=recip(1-P)
    vel=[(h+(P*iP).scale(9,4)).scale(1,2) for h in ii]
    return s,u,v,z,l,eta,P,g,det,W,RR,w0,w,vel

def recip(x):
    d=x.d;m=x.z.get(0,0);H=x.norm0()
    assert m>x.e
    y=C.rat(K,m,d) if H*3<5*m else C.rat(3*K,2*H,d)
    cap=trial.keep(d);b=x.core()
    best=None
    for j in range(24):
        p=min(cap,30 if j==0 else max(30,good+36))
        defect=1-b.mul(y,p)
        good=J-defect.norm.bit_length()
        if p==cap:
            t=defect.norm+ceil(x.e*y.norm,K)
            if t<K//2 and (best is None or t<best[0]):best=(t,y)
            if best and (t>=best[0]*2 or good>=cap-16 or j>=12):
                t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
        pp=min(cap,max(35,good*2+32))
        if pp>p+3:
            defect=1-b.mul(y,pp)
        y=(y+y.mul(defect.core(),pp)).core().prune(pp).core()
        assert y.norm<K<<30
    if best:
        t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
    raise AssertionError('reciprocal failure')
class V:
    __slots__=('a','m')
    z=[]
    def __init__(self,a,m=0):
        self.a=a if type(a)==C else const(a)
        self.m=m
    def __neg__(self):return V(-self.a,self.m)
    def __add__(self,q):
        if type(q)!=V:
            if type(q)==int and q==0:return self
            q=V(q)
        if not self.a.norm:return q
        if not q.a.norm:return self
        assert self.m==q.m
        return V(self.a+q.a,self.m)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def __mul__(self,q):
        if type(q)!=V:
            if type(q) in (int,F):
                return V(self.a.scale(q.numerator,q.denominator),self.m)
            assert type(q)==C
            return V(self.a*q,self.m)
        r=self.a*q.a
        overlap=self.m&q.m
        for i in I:
            if overlap&(1<<i):r=r*V.z[i]
        return V(r,self.m^q.m)
    __rmul__=__mul__
    def inv(self):
        assert self.m==0
        return V(recip(self.a))
    def pw(self,i,n):
        assert self.m==0
        return V(powr(self.a,i,n))
    def __truediv__(self,q):
        if type(q)==V:return self*q.inv()
        return V(self.a.scale(q.denominator,q.numerator),self.m)
def times(a,b):
    v=V(1)
    for t in (a,b):v=v*t
    return v
def rprod(v):
    r=V(1)
    for y in v:r=r*y
    return r
def sym(fn,n=3):
    ret=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            ret[i][j]=ret[j][i]=fn(i,j)
    return ret
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def mv(A,y):return [dot(x,y) for x in A]
def sandwich(A,B):
    r=[mv(B,x) for x in A]
    return sym(lambda i,j:dot(A[i],r[j]))
def mix(A,c,B,d):return sym(lambda i,j:A[i][j]*c+B[i][j]*d)
def diag3(A):return [A[i][i] for i in I]
def nom(A):
    return [A[i][j].a for i,j in cwr(I,2)]
def adj3(A):
    return sym(lambda i,j:minor(A,i,j))
def det3(A,co=None):
    if co==None:co=adj3(A)
    return dot(A[0],co[0])
def finiteinv(A,idet=None):
    co=adj3(A)
    if idet==None:idet=det3(A,co).inv()
    return sym(lambda i,j:co[i][j]*idet)
def powerconst(x,p,q):
    return V(fr(F(x),p,q))
def vars22(vals,pr=True):
    s,u,v,z,l,eta,P,g,det,W,RR,w0,w,vel=vfield(vals,pr)
    V.z=z
    s,P,g,det,w0,w=map(V,[s,P,g,det,w0,w])
    Z,l,eta,W,vel=[[V(h) for h in y] for y in [z,l,eta,W,vel]]
    n=[V(1,1<<i) for i in I]
    pair=dict(zip(cwr(I,2),RR))
    R=sym(lambda i,j:V(pair[i,j],(1<<i)^(1<<j)))
    d=[n[i]*W[i] for i in I]
    M=sym(lambda i,j:(W[i] if i==j else 0)-P*d[i]*d[j])
    mG=P/w
    G=sym(lambda i,j:(W[i].inv() if i==j else 0)+mG*n[i]*n[j])
    U=finiteinv(R)
    Vv=mix(G,F(6,5),sandwich(G,R),F(1,5))
    B=mix(G,F(1,5),U,F(6,5))
    Q=mix(mix(Vv,F(4,5),B,F(-1,5)),1,G,F(-23,25))
    Zr=mix(Vv,F(-4,25),B,F(6,25))
    # L = (M− V^{-1})/a since V=(M-a L)^{-1}
    dV=adj3(Vv)
    detV=det3(Vv,dV)
    iv=detV.inv()
    L=sym(lambda i,j:5*(M[i][j]-iv*dV[i][j]))
    # densities
    abar=(1-P)+F(9,4)*P*dot(Z,eta)
    rho=F(1,2)*det.pw(1,5)*(abar*F(729,64)).pw(3,5)*(1-P).pw(-3,10)
    rhol=rprod([(1-s*t).pw(3,4)*a0.pw(-1,2) for t,a0 in zip(Z,l)])
    rho=rho*rhol*rprod([g.inv()]*3)
    m1=(1-P).pw(-5,7)*w.pw(-2,7)
    N=[t.pw(5,7)*x.pw(2,7)*m1 for t,x in zip(l,W)]
    T=s.pw(19,14)
    T2=s.pw(5,2)
    m=dot(Z,N)
    S=[Z[i]*N[i] for i in I]
    v0=1+T*m
    ze=[v0.inv()];ze.extend([ze[0]*T*t for t in S])
    # det f(Pi)=.2^.6*1.2^2.4 detR^.2 detM^.8 / (detV detM²)
    # A0 = c0 * (prod(N/W)/w)^.08 * m^k / (detf v0^2.478)
    # detR=prod(eta²/L)*det*(1-P)^2/abar²/g³
    # input a0=AC determines the constant of the correction
    ac=V(normpole()).inv()*F(4,9)*powerconst(F(4,9),9,4)
    pi1=F(7,19);pi2=F(1,7)
    gt=(pi1*pi2**2*(1-pi1)**4*(1-pi2)**8)/(F(1,5)**3*F(6,5)**12)
    c0=powerconst(gt,1,5)*ac.pw(12,95)
    phi=c0*detV*g.pw(3,5)*abar.pw(2,5)*det.pw(-1,5)*(1-P).pw(-2,5)
    phi=phi*w.pw(28,25)*rprod([w1.pw(28,25)*q.pw(1,5)*t.pw(-2,5) for w1,q,t in zip(W,l,eta)])
    # prod N^.08
    phi=phi*rprod([x.pw(2,25) for x in N])
    t0=phi*v0.pw(-2*25*19-8*19-3*25,25*19)
    A0=t0*m.pw(3,19)
    Ai=[t0*T2*x*x*(1+T*(m-x)).pw(3,19) for x in S]
    b=[((F(8,25)+F(3,19)+2)*x-F(52,25))*F(10,7) for x in ze]
    return s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho

pairs=list(cwr(I,2))
cf=[1 if i==j else 2 for i,j in pairs]
def block(A,r,P,W,d):
    y=mv(A,d)
    q=dot(y,d)
    t=[P*x for x in d]
    # D_i=W_i e_i e_i^t - t_i(e_i d^t+d e_i^t)
    diag=sym(lambda i,j:W[i]*W[j]*A[i][j]*A[i][j]-2*A[i][j]*(W[i]*t[j]*y[i]+W[j]*t[i]*y[j])+2*t[i]*t[j]*(q*A[i][j]+y[i]*y[j]))
    c=[[cf[x]*(W[i]*A[i][k]*A[i][l]-t[i]*(A[i][k]*y[l]+A[i][l]*y[k])) for x,(k,l) in enumerate(pairs)]for i in I]
    def double(x,h):
        i,j=pairs[x];k,l=pairs[h]
        u=A[i][k]*A[j][l]
        if k!=l:u=u+A[i][l]*A[j][k]
        return cf[x]*u
    v=sym(double,6) if r else None
    return diag,c,v
def hv(nf,A,pr=True):
    s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho=A
    qw=mv(Q,d)
    lin=[W[i]*Q[i][i]-2*P*d[i]*qw[i] for i in I]
    e=[cf[t]*Zr[i][j] for t,(i,j) in enumerate(pairs)]
    A1,C1,E1=block(Vv,True,P,W,d)
    A2,C2,E2=block(B,True,P,W,d)
    A3,_,_=block(G,False,P,W,d)
    # ratio variables
    m1=F(12,5)
    T=mix(Q,1,Zr,-m1)
    H=sym(lambda i,j: A1[i][j]*F(4,5)+A2[i][j]*F(1,5)-A3[i][j]*F(23,25)-lin[i]*lin[j]+2*P*d[i]*d[j]*T[i][j])
    C=[[F(-4,25)*C1[i][x]-F(6,25)*C2[i][x]-lin[i]*e[x] for x in range(6)] for i in I]
    E=sym(lambda x,y:F(4,125)*E1[x][y]+F(36,125)*E2[x][y]-e[x]*e[y],6)
    # corrections
    consth=F(152,875)*F(19,21)
    f0=A0*consth
    iw0=w0.inv()
    rv=[Z[i]*W[i]*iw0 for i in I]
    v0=[cf[k]*n[i]*n[j]*iw0 for k,(i,j) in enumerate(pairs)]
    L0=dot(n,mv(L,n))*iw0
    q0=f0*(b[0]+m1*(w-F(1,4))-2*L0)
    for i in I:
        for j in range(i,3):
            H[i][j]=H[j][i]=H[i][j]+q0*rv[i]*rv[j]
        for j in range(6):
            C[i][j]=C[i][j]+f0*rv[i]*v0[j]
    for i in I:
        we=P*Z[i]*W[i]
        fac=(1-we).inv()
        v=P*Z[i]*fac
        dd=-we*fac
        f=Ai[i]*consth
        q=f*(b[i+1]+m1*(we-F(1,4))-2*v*L[i][i])
        H[i][i]=H[i][i]+q*dd*dd
        j=pairs.index((i,i))
        C[i][j]=C[i][j]+f*dd*v
    # J=(1+a)I+a R G, Jt R^-1 J=(1+a)^2 U+2a(1+a)G+a^2 G R G
    # a^2 G R G=a V−a(1+a)G
    GA=mix(mix(U,F(36,25),G,F(6,25)),1,Vv,F(1,5))
    light=[n[i]*vel[i] for i in I]
    gv=mv(G,mv(R,light))
    bvec=[d[i]*(6*light[i]+gv[i])/5 for i in I]
    sig=F(27,200)
    H=sym(lambda i,j:H[i][j]-sig*(P*d[i]*d[j]*GA[i][j]+bvec[i]*bvec[j]/8))
    return H,C,E
def schur(rr,k):
    H,C,E=rr
    assert len(E)==k
    v=E[0][0]
    iv=v.inv()
    tb=[r[0] for r in C]
    te=E[0][1:]
    u=[f*iv for f in tb]
    b=[f*iv for f in te]
    h=sym(lambda i,j:H[i][j]-u[i]*tb[j])
    r=[[C[i][j+1]-u[i]*te[j] for j in range(k-1)] for i in I]
    m=sym(lambda i,j:E[i+1][j+1]-b[i]*te[j],k-1)
    return (h,r,m),v

def togroup(v,p):
    z=[h.degree(0).prune(p) for h in v]
    shape=[1+max((unpack(k)[j] for a in z for k in a.z),default=0) for j in I]
    def make(a):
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
        return ((y*unit)//den).astype(np.int64),ceil(a.e*unit,K)+1
    return [make(a) for a in z]
def positive(z):
    (a,p),(b,q),(c,r),(d,t),(e,u),(f,v)=z
    a=a.astype(object)-(p+q+r)
    d=d.astype(object)-(q+t+u)
    f=f.astype(object)-(r+u+v)
    b=b.astype(object);c=c.astype(object);e=e.astype(object)
    assert all(type(u.flat[0]) is int for u in (a,b,c,d,e,f))
    if min(a.min(),d.min(),f.min())<=0:return False
    t=a*d-b*b
    if t.min()<=0:return False
    return (t*f+2*b*c*e-d*c*c-a*e*e).min()>0

def verify(n):
    r=vars22(choose(n))
    rho=r[-1].a
    lo=rho.z[0]-rho.posnorm()
    hi=rho.norm
    assert lo>=K and hi<=4*K
    v=hv(n,r)
    piv=[]
    for i in range(6):
        v,f=schur(v,6-i)
        assert not f.m and f.a.z[0]>f.a.e
        piv.append(f.a.z[0]-f.a.e)
    h=v[0]
    assert all(not h[i][j].m for i,j in pairs)
    group=togroup(nom(h),19)
    assert positive(group)
    print(n,lo*1000//K,ceil(hi*1000,K),min(piv)*10**5//K,
          *(group[0][0].shape),max(e for a,e in group),flush=True)
if __name__=="__main__":
    for n in range(16):verify(n)
