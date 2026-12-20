# Integer Bernstein tables of the 84 reference fields on panels 7 to 15.
from force import *
import struct
rt=Path(__file__).parent
(rt/"fields").mkdir(exist_ok=True)
def fields(vals):
    s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho=vars22(vals)
    # P=s^{9/4}, w_0=1-P omega. Columns omitted zero.
    l=[V(z) for z in vals[6:9]]
    e=[q.pw(1,2) for q in W]
    iv=[q.pw(-1,2) for q in W]
    rw=w.pw(1,2)
    xy=[x*y for x,y in zip(e,n)]
    beta=P/(1+rw)
    J=sym(lambda i,j:(V(1) if i==j else 0)-beta*xy[i]*xy[j])
    ij=sym(lambda i,j:(V(1) if i==j else 0)+beta/rw*xy[i]*xy[j])
    A=[[J[i][j]*e[j] for j in I]for i in I]
    H=[[ij[i][j]*iv[j] for j in I]for i in I]
    # S=J^{1/2} sqrtW Zr sqrtW J^{1/2}/.24 ; Pi=.24 ij invsqrt W L invsqrt W ij - .2
    SS=sandwich(A,Zr); pi=sandwich(H,L)
    S=sym(lambda i,j:SS[i][j]*F(25,6))
    Pi=sym(lambda i,j:pi[i][j]*F(6,25)-(F(1,5) if i==j else 0))
    m1=(1-P).pw(-5,7)*w.pw(-2,7)
    N=[t.pw(5,7)*x.pw(2,7)*m1 for t,x in zip(l,W)]
    T=s.pw(19,14)
    v0=1+T*dot(Z,N)
    xi=[v0.inv()];xi.extend([xi[0]*T*t*x for t,x in zip(Z,N)])
    # g_i=n_i sqrt(W_i /omega)
    g=[x*w0.pw(-1,2) for x in e]
    F0=[P,w,w0,rw,P*w0,s.pw(9,8)*w0.pw(1,2),T,V(vals[22]),A0]
    F1=[*W,*N,*g,*[P*q*y for q,y in zip(Z,W)],*xi,*Ai]
    F2=[a[i][j] for a in (S,Pi) for i,j in pairs]
    HM=sym(lambda i,j:P*d[i]*d[j]*(Q[i][j]-F(12,5)*Zr[i][j]-F(2,25)*G[i][j]))
    RM=[]
    for k in I:
        b0=(P*Z[k]*W[k])/w
        m2=sym(lambda i,j:J[i][k]*J[j][k]-b0*P*xy[i]*xy[j])
        Q0=sym(lambda i,j:(dot(S[i],m2[j])+dot(S[j],m2[i]))*F(1,2))
        RM.extend([Q0[i][j] for i,j in pairs])
    # diagonal splitting and exact trial prices
    g0=[z*t for z,t in zip(g,n)]
    sp=sym(lambda i,j:e[i]*Zr[i][j]*e[j]*F(25,6))
    rad=dot(g0,mv(sp,g0))
    tau=(sum(diag3(S))-w*rad)*F(1,2)
    shift=tau-rad
    frame=sym(lambda i,j:sp[i][j]+shift*g0[i]*g0[j])
    r1=dot(n,mv(R,n))/(w0*w)
    l1=dot(n,mv(L,n))/(w0*w)
    raw=[P*(F(1,5)-F(2,15)*r1)]
    lp=[l1]
    for i in I:
        si=1-P*Z[i]*W[i]
        raw.append(F(1,5)*si-F(2,15)*R[i][i]/W[i])
        lp.append(L[i][i]/(W[i]*si))
    lin=[F(2,25)-v for v in raw]
    qlin=(sum(raw[1:])-3*w*(F(1,5)-F(2,15)*r1))*F(1,2)
    small=[lin[i+1]-qlin*g0[i]*g0[i] for i in I]
    out=F0+F1+F2+[HM[i][j] for i,j in pairs]+RM
    out.extend([frame[i][j] for i,j in pairs]+[shift,tau]+lin+lp+[qlin]+small)
    assert len(out)==84
    for i,f in enumerate(out):
        j=i-28 if i<64 else (i-64 if i<70 else -1)
        assert f.m==(0 if j<0 or (12<=j<18) else (1<<pairs[j%6][0])^(1<<pairs[j%6][1]))
    return [q.a for q in out]
def kept(a,pr=27):
    a=a.prune(pr)
    b={};e=a.e
    for k,c in a.z.items():
        ind=unpack(k)
        if max(ind)>18 or sum(ind)>24:e+=abs(c)
        else:b[k]=c
    return C(b,e,0)
def save(i,prec=27):
    trial.unit=1<<31
    coeff=fields(choose(i)); path=rt/'fields'/('panel_%02d.bin'%i)
    tab=[]
    with open(path,'wb') as f:
        f.write(struct.pack('<i6d',i,*map(float,PAR[i])))
        for a in coeff:
            b,e=trial.toBern(kept(a,prec),prec)
            b=np.ascontiguousarray(b)
            if np.max(abs(b))>=1<<42:raise ValueError
            tab.append((e,b.size,*b.shape));f.write(struct.pack('<3iq',*b.shape,e));f.write(b.tobytes())
    print(i,len(tab),np.max(tab,axis=0),sum(x[1] for x in tab),flush=True)
if __name__=="__main__":
    for i in list(map(int,sys.argv[1:])) or [10,9,8,7,11,12,13,14,15]:save(i)
