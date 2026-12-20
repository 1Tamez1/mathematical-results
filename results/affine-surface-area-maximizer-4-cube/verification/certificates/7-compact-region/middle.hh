#pragma once
#include "near.hh"
namespace enclosure{
inline double lnab(double x){
   assert(x>0&&isfinite(x));int n;
   double y=2*frexp(x,&n);--n;
   double z=(y-1)/(y+1),t=z*z,q=1./35;
   for(int i=33;i>=1;i-=2)q=1./i+t*q;
   return n*.693147180559945309417232121+2*z*q;
}
inline b ln(b x){
   return b::two(lnab(x.lo())-5.e-12,lnab(x.hi())+5.e-12);
}
inline b logphi(mat p){
   return freq(.2)*(ln(det3(p))+4*ln(det3(id()-p)));
}
inline mat pinv(mat p){
    return freq(.2)*invs(p)-freq(.8)*invs(id()-p);
}
inline b entropy(b y,double s){
   if(y.lo()<=s&&s<=y.hi())return 0;
   b t=y.lo()>s?y.lo():y.hi();
   return t-s-b(s)*ln(t/s);
}
inline b Kbox(b x,b k1){
   auto l=x.lo(),h=x.hi();
   b a=KP(l+1),q=KP(h+1);
   double floor=(l>0?a.lo():(h<0?q.lo():0));
   auto both=b::two(max(0.,floor-1e-10),max({0.,a.hi(),q.hi()})+1e-10);
   return meet(both,b::two(0,max(0.,(x*k1).hi())));
}
inline mat gder(mat p){
    mat d=p-freq(.2)*id();
    mat z=d*d+freq(.16)*id();
    return freq(.8)*p*p*invs(z);
}
struct Relative {
   const Fit& f;
   mat Pi0,S0;
   b lf0,lambda;
   double e;
   bool good=false;
   Relative(const Fit& base):f(base){
      if(!f.good)return;
      Pi0=mm(f.r.Pt.mid());
      S0=pinv(Pi0);lf0=logphi(Pi0);
      e=(b(f.radS)+bound(S0-mm(f.r.St.mid()))).hi();
      if(!(e<.3))return;
      lambda=1/ipow(1-b(2.5/16)*e,16);
      good=true;
   }
};
struct Shape {
    const Relative& a;
    const Fit& f;
    const Region& r;
    v u{},h{};
    mat Tdiff,J[3],G[3];
    Curvature c;
    b psi,base,rt[4];
    vec grad,ld;
    b lv;
    bool ok=false;
    Shape(const Relative& r0,v u0,v h0):a(r0),f(a.f),r(f.r),u(u0),h(h0),c(f){
       if(!a.good)return;
       if(!c.boxes(u,h))return;
       vec vu=vv(u), z=transpose(r.Z)*vu;
       Tdiff=combo(u,f.ST)-sym(r.S*sq(z));
       loop(k)J[k]=f.ST[k]-sym(r.S*(outer(r.Z[k],z)+outer(z,r.Z[k])));
       vec hu=f.H*vu;
       psi=dot(vu,hu);grad=2*hu;
       b du=ip(u,r.D[0]);
       b normz=square(r.P*du)/r.w[0];
       loop(i) normz=normz+r.w[i+1]*square(b(u[i]));
       psi=meet(psi,mixin(f.core(vu),(b(f.dH)*normz).hi()));
       b zval=meet(quad(f.Lmat,vu),mixin(quad(r.St,z),(b(r.aS0)*normz).hi()));
       lv=freq(.68)-freq(.776)*zval;
       ld=f.Lgrad-freq(1.552)*(f.Lmat*vu);
       vec g2=2*(r.Htr*vu);
       loop(i)grad[i]=meet(grad[i],mixin(g2[i],(b(2*f.dH)*root(normz)*f.zzf[i]).hi()));
       loop4(i){
          b s=r.sw[i],x=dot(r.D[i],vu);
          if(!i){
             v y=u;sort(y.a,y.a+3);
             double m0=y[1];
             x=meet(x,m0+dot(r.D[0],vu-vv(v{m0,m0,m0})));
             x=meet(x,dot(vu+vv(v{1,1,1}),r.D[0])-1);
          }
          b d=1+x;
          if(d.lo()<=1.e-9)return;
          b w=r.w[i],y=w-s*x;
          rt[i]=i?b(1)+u[i-1]:meet(1+dot(r.A[0],vu),y/w);
          if(rt[i].lo()<=0)return;
          b B=r.B[i]-kappa*s*x;
          b pw=power(d,-19,21),kp=rr0*(1-pw),k=Kbox(x,kp);
          b kpp=kpp0*pw/d,lp=rr0*(1-sigma*pw),l=d*kp;
          b a1=y*kp,al=y*l,ad=kpp-s*lp,ald=y*lp-s*l;
          b lc=y/L0-w*f.ell[i];
          lv=lv+rt[i]*f.lin[i]+r.c[i]*(B*k+lc*l);
          ld=ld+r.c[i]*(B*kp-kappa*s*k+lc*lp-s*l/L0)*r.D[i];
          b ff=B*k-s*x*l*f.ell[i],fd=B*kp-kappa*s*k-s*(l+x*lp)*f.ell[i];
          mat Y=r.Pi*reciprocal(at);
          vec YU=dirprod(Y,r.U[i]);
          b yc=dot(vu,YU);
          psi=psi+r.c[i]*(ff-a1*yc);
          grad=grad+r.c[i]*((fd-ad*yc)*r.D[i]-a1*YU);
          b M=r.c[i]/at;
          Tdiff=Tdiff+M*(al*r.Diam[i]-a1*c.Dc[i]);
          mat W=ald*r.Diam[i]-ad*c.Dc[i];
          loop(j)J[j]=J[j]+M*(r.D[i][j]*W-a1*r.U[i][j]);
       }
       base=1+ip(u,f.os)+psi;
       lv=meet(lv,base-inn(r.Pi,r.S+Tdiff));
       vec d0=deriv(-1.*r.Pi)+f.os;
       loop(i)ld[i]=meet(ld[i],d0[i]);
       c.secant(h,J,G,false);
       ok=true;
    }
    vec deriv(mat C) const{return grad+dirprod(C,J);}
    b value(mat C)const{return psi+inn(C,Tdiff);}
    double minaff(int db=0)const{
       mat T=r.S+Tdiff,C=.5*id()-r.Pi;
       mat Q=c.Q2(C,false);
       vec g=f.os+deriv(C);
       b mcen=lv+trmin(T);
       // Also use the Gram shift at the midpoint to avoid double use of T radius
       mat Tc=mm(sym(T.mid()));
       b mc2=base+inn(C,T)-.5*trace(Tc)+trmin(Tc)-freq(.866026)*bound(T-Tc);
       b m=max(mcen.lo(),mc2.lo());
       auto diff=gram(G);
       b lo=b(lowerq(m,g,Q,h))-freq(.866026)*root(b(var2(diff,h)));
       if(db)printf("m[%g, %g] lo %g ",m.x,m.e,lo.lo());
       return lo.lo();
    }
    double getscale(const eigen& eig)const{
       auto t=eig.d;
       double l=base.x-inn(r.Pi.mid(),r.S.mid()+Tdiff.mid());
       double s=base.x;
       if(s<.01)s=.2;
       for(int iter=0;iter<5;iter++){
          auto b0=t/s,y=pp(b0);
          double res=l+dot(t,y)-s;
          if(abs(res)<1.e-12)return s;
          v der{};
          loop(k)der[k]=bit(b0[k])/(.2/bit(y[k])+.8/bit(1-y[k]));
          double n=s+res/max(.2,1-sum(der));
          s=clamp(n,.06,2000.);
       }
       return s;
    }
};
}









