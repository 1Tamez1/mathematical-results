#pragma once
#include "gram.hh"
namespace enclosure{
// -tr|T| from a free positive definite majorant
inline double shiftedMinimum(const Shape& p,const eigen& eg){
    mat T=p.r.S+p.Tdiff;
    mat U=mm(sym(T.mid())),D=T-U;
    v a;
    loop(i){
       v x=tran(eg.V)[i],c=T.rad()*ab(x);
       loop(k)c=c+p.h[k]*(ab(p.G[k].mid()*x)+p.G[k].rad()*ab(x));
       a[i]=max(.08,sqrt(bit(eg.d[i])+dot(c,c)));
    }
    mat R=mm(sym(eg.op(a)));
    if(!pd(R))return -1.e6;
    mat B=invs(R),A=.5*(id()-sym(B*U)),C=A-p.r.Pi;
    b q=.25*(inn(U,B*U)-trace(R));
    b m=p.base+inn(C,T);
    m=meet(m,p.lv+inn(A,T));
    Loss pen=Loss(D,p.G,B,id()).times(.25);
    vec g=p.f.os+p.deriv(C);
    auto g1=p.ld+dirprod(A,p.J);
    loop(i)g[i]=meet(g[i],g1[i]);
    mat Q=p.c.Q2(C,false);
    return lowerq(q+m-pen.q,g-pen.g,Q-pen.Q,p.h);
}
// Separate the two scale directions. All comparisons retain m>0.
inline bool localCost(const Shape& p,double m,double wp,double wm,double sl,double low){
    if(!(m>0&&low>0))return false;
    double pos=max(0.,wp),neg=max(0.,-wm);
    double c1=max(pos,(.5*(b(pos)+square(b(pos))/low)).hi());
    double c2=(.5*square(b(neg))/low).hi();
    if(m>max(c1,c2))return true;
    const auto& r=p.r;
    mat Q=-freq(.776)*sym(r.Z*r.S*transpose(r.Z));
    loop4(i){
       const auto& d=p.c.dp[i];
       Q=Q+(.5*r.c[i]*(d.ff-d.ag*inn(r.Pi,r.Diam[i])/at))*sq(r.D[i]);
    }
    double ll=lowerq(p.lv,p.ld,Q,p.h),lh=upperq(p.lv,p.ld,Q,p.h);
    if(!(ll>max(c1,c2)))return false;
    auto improved=[&](b u){
        b z=freq(.6)-u*(b(lh)-m)/sl;
        b gain=.5*(1+z/root(square(z)+freq(.64)));
        return (b(m)+gain*(b(ll)-m)).lo();
    };
    if(c1>=m&&!(improved(1)>c1))return false;
    if(c2>=m&&!(improved(1+b(neg)/c2)>c2))return false;
    return true;
}
struct Mover{
    const Shape& p;
    const Relative& a;
    const Region& r;
    v h;
    int why=0;
    explicit Mover(const Shape& s):p(s),a(s.a),r(s.r),h(s.h){}
    static b linentropy(b x,double dx,b s,double sy){
       // secant factor: smallest at maximum x and s
       b u=x.hi(),y=b(u.hi())+dx;
       b z=sy;
       b A=u*z,B=s*y;
       return square(s)*(7*A+8*B)/(3*u*(square(A)+6*A*B+3*square(B)));
    }
    bool check(int db=0){
       auto fail=[&](int k){why=k;return false;};
       if(!p.ok)return fail(1);
       double m=p.minaff(db);
       bool ext=vmax(ab(p.u)+p.h)>1.25;
       eigen eg(r.St.mid()+p.Tdiff.mid());
       if(m<.35)m=max(m,shiftedMinimum(p,eg));
       if(!(m>0)&&!ext)return fail(2);
       b pm=1;
       loop4(i)pm=pm*(b(p.rt[i].hi())+var0(r.A[i],h));
       if(b(m).lo()>(freq(1.8)*power(pm,2,25)).hi()){why=7;return true;}
       // choose a scale and a target matrix
       double sc=p.getscale(eg);
       if(!(sc>.005&&sc<1.e5))return fail(3);
       mat R=mm(sym(eg.op(pp(eg.d/sc))));
       if(!pd(R)||!pd(id()-R))return fail(3);
       mat SA=pinv(R),D=SA-a.S0,Y=gder(R);
       mat C=Y-a.Pi0;
       b qw=inn(SA,R)-inn(a.S0,a.Pi0)-inn(Y,D);
       b deltaS=qw-inn(C,r.S)-1;
       vec gw=p.deriv(C)+p.f.os;
       v ds=gw.mid()/max(.18,-deltaS.x);
       if(dot(ab(ds),h)>.30*sc)ds=ds*(.30*sc/dot(ab(ds),h));
       vec slope=vv(ds);
       double hs=var0(slope,h);
       if(!(hs<.35*sc))return fail(3);
       const double sl=(b(sc)-hs).lo(),sh=(b(sc)+hs).hi();
       mat ds0=r.S+D;
       mat Uc=p.Tdiff+(1-b(sc))*r.S;
       mat V=Uc-b(sc)*D;
       mat M[3],M0[3];
       loop(k){M[k]=p.G[k]-slope[k]*ds0;M0[k]=p.G[k]-slope[k]*r.S;}
       b v2=inn(V,V);
       vec v1=2*dirprod(V,M);
       mat v0=gram(M);
       // W
       b wn=p.base-b(sc)+inn(C,Uc)+b(sc)*qw;
       gw=gw+deltaS*slope;
       mat Qw=p.c.Q2(C,false);
       b cal=freq(.3125)/b(sl);
       mat U0=gram(M0);
       b up=freq(.625)*a.e*(b(bound(Uc))+root(b(var2(U0,h))));
       double wp=upperq(wn+up,gw,Qw,h);
       double wm=lowerq(wn-up-cal*v2,gw-cal*v1,Qw-cal*v0,h);
       if(ext&&wm<-.12){
          auto w1=Loss(V,M,jrad(R),id()).times(1/b(sl));
          wm=max(wm,lowerq(wn-up-w1.q,gw-w1.g,Qw-w1.Q,h));
       }
       if(db)printf("scale %.5g hs %.5g W [%.5g,%.5g] up %.5g ",sc,hs,wm,wp,up.hi());
       if(wp>=m&&m<=0&&!ext)return fail(4);
       // lower gap at chosen scale
       mat c1=a.lambda*(R-a.Pi0);
       b qs=a.lambda*(a.lf0-logphi(R))+inn(c1,a.S0);
       b qc=p.psi+inn(c1,Uc)+b(sc)*qs;
       vec g=p.deriv(c1)+(qs-inn(c1,r.S))*slope;
       b pen=freq(.145)*a.lambda/b(sl);
       Loss l0=Loss(v2,v1,v0).times(pen);
       if(ext){
          mat W0=a.S0+2.5*id();
          mat Rc{},R1[3];
          loop(i)R1[i]=M[i]+slope[i]*(SA+2.5*id());
          if(lowerdiag(Uc+b(sc)*W0,R1,h,Rc)){
             auto u1=Loss(V,M,R,Rc).times(a.lambda);
             if(u1.estimate(h)<l0.estimate(h))l0=u1;
          }
       }
       mat Q=p.c.Q2(c1,false)-l0.Q;
       qc=qc-l0.q;g=g-l0.g;
       if(db)printf("q0=%.5g+-%.5g ",qc.x,qc.e);
       loop4(i){
           b x=p.rt[i];double dx=var0(r.A[i],h);
           qc=qc+delta*entropy(x,sc);
           g=g+delta*((1-b(sc)/x)*r.A[i]-ln(x/sc)*slope);
           Q=Q+delta*linentropy(x,dx,sc,sh)*sq(r.A[i]-(x/sc)*slope);
       }
       qc=qc+freq(.68)*entropy(1,sc);
       g=g+freq(.68)*ln(b(sc))*slope;
       Q=Q+freq(.68)*linentropy(1,0,sc,sh)*sq((1/b(sc))*slope);
       double low=lowerq(qc,g,Q,h);
       if(!(low>0))return fail(5);
       b w2=.5*(b(max(0.,wp))+square(b(max(abs(wm),abs(wp))))/b(low));
       if(db)printf("qc=%.5g+-%g grad %.5g qlow=%.5g w2=%.5g\n",qc.x,qc.e,var0(g,h),low,w2.hi());
       double cutoff=max({wp,w2.hi(),1e-14});
       if(m>cutoff||localCost(p,m,wp,wm,sl,low)){why=8;return true;}
       if(m>=.35&&localCost(p,shiftedMinimum(p,eg),wp,wm,sl,low)){why=8;return true;}
       if(ext&&product(p,0,0,cutoff)){why=6;return true;}
       return fail(4);
    }
};
}

