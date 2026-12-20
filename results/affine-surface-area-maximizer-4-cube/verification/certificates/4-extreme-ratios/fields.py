# Integer Bernstein tables of the 40 reference fields on the sixteen panels.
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
    out=F0+F1+F2
    assert len(out)==40
    for i,f in enumerate(out):
        j=i-28
        assert f.m==(0 if j<0 else (1<<pairs[j%6][0])^(1<<pairs[j%6][1]))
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
    for i in list(map(int,sys.argv[1:])) or range(16):save(i)
