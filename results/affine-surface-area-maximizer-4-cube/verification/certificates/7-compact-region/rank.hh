#pragma once
#include "direct.hh"
namespace enclosure{
inline b lf1(b p){return freq(.2)*ln(p)+freq(.8)*ln(1-p);}
inline b affineG(b j,b beta){
    b p=(beta-j)/(1-j);
    return j-beta*ln(p)-(1-beta)*ln(1-p)-j*ln(j/p);
}
struct Rank{
 const Fit& f;
 const Region& r;
 const Tail& t;
 bool ok=false;
 b base,ap,kap,ell,lin0,q,h,S0;
 v tr,di;
 b rad,tau0,mix0;v pos;
 double price;
 Rank(const Fit& ff,const Tail& tt,double pr):f(ff),r(f.r),t(tt),price(pr){
    if(!f.good||!t.ok||r.id<0||f.radS>.32)return;
    h=r.axis0;
    b hmin=r.rw0;
    b inv=1/hmin;
    b dp=freq(.00103)*positive(inv-1)+freq(.00103)*min(r.P.hi(),r.w[0].hi())*inv*inv*inv;
    b err=freq(.0068)*inv*inv+freq(1.2)*dp*(freq(2.003)*inv+dp)+freq(.00102)*h.mag();
    mat low=r.frame-err.hi()*id(),high=r.frame+err.hi()*id();
    auto eg=eigen(r.frame.mid()).d;
    double m1=vmin(eg)-normop(r.frame.rad())-err.hi()-1.e-6;
    if(m1<=.01||!robust(low-m1*id()))return;
    // Refine the smallest eigenvalue bound.
    double mx=vmax(eg)+normop(r.frame.rad())+err.hi()+1.e-6;
    if(!robust(mx*id()-high))return;
    for(int it=0;it<4;it++){
       double val=.5*(m1+eg[0]);
       if(val>m1&&robust(low-val*id()))m1=val;else eg[0]=val;
    }
    ap=m1;
    mat diff=r.frame-r.tau*id();
    b delta0=freq(.00204)*bound(diff);
    rad=b(err.hi())+delta0;
    tau0=r.tau-rad;
    vec zz0=diff*r.g;
    mix0=err.hi()+b(len(mag(zz0)));
    loop(i)pos[i]=1;
    q=r.qlin;
    loop(i){
       b wi=r.w[i+1];
       b er=raw_error(r,i+1)+freq(.00202)*r.D[0][i]*q.mag();
       if(i<2)pos[i]=(freq(1.00201)*power((r.NN[i]/r.W[i])*(r.W[2]/r.NN[2]),7,5)).hi();
       tr[i]=mixin(r.resid[i],er.hi()).lo();
       double v1=high[i][i].hi();
       loop(j)if(i!=j)v1+=high[i][j].mag();
       di[i]=min(mx,v1+1e-10);
    }
    if(!robust(mm(diag(di))-high))loop(i)di[i]=mx;
    lin0=f.lin[0].lo();
    ell=f.ell[0];
    kap=r.c[0]*rr0;
    S0=freq(.68)+q+lin0;
    base=3*lf1(freq(.2))-price-1+2*affineG(delta,freq(.2));
    ok=true;
 }
 // C+A x+B x^2 +D (1+sigma x-d^sigma)
 static b minax(b C,b A,b B,b D,double l,double u){
    b x=b::two(l,u)-1;
    double z=x.x;
    double a=A.x,b0=B.lo(),d=max(0.,D.lo());
    for(int i=0;i<4;i++){
       double t=max(l,min(u,1+z)),c=sig*pow(t,sig-1);
       double g=a+2*b0*z+d*(sig-c);
       double gp=max(.001,2*b0+(1-sig)*d*c/t);
       z=clamp(z-g/gp,l-1,u-1);
    }
    b p=b(1)+z;
    if(p.lo()<=0)return b(-1e10);
    if(D.lo()>0){
       b d0=power(p,2,21)/p;
       C=C+D.lo()*(1-d0*(1+(1-sigma)*z));
       A=A+D.lo()*sigma*(1-d0);
    }else{
       b T1=1+sigma*(b(l)-1)-power(b(l),2,21);
       b T2=1+sigma*(b(u)-1)-power(b(u),2,21);
       C=C+b(D.lo())*max({0.,T1.hi(),T2.hi()});
    }
    if(B.lo()>0){
       C=C-b(B.lo())*square(b(z));
       A=A+2*b(B.lo())*z;
    }else C=C+b(B.lo())*square(x);
    return C+A*x;
 }
 b axis(double dl,double dh,double a,int neg)const{
    b x=b::two(dl,dh)-1;
    b w=r.w[0],P=r.P;
    b diff=neg?(h-a):b(0);
    b f0=(freq(.2)+neg)/at;
    b y=w*(f0-ell);
    b C=S0-w*diff;
    b A=q-P/w*lin0-(w-P)*diff+kap*(1-sigma)*y;
    b B=P*(freq(.776)*h+diff-kap*(1-sigma)*f0);
    b D=kap*(r.B[0]/sigma+y-P*x*(kappa/sigma+f0));
    return minax(C,A,B,D,dl,dh);
 }

 bool check(v lo,v hi,int db=0)const{
    if(!ok)return false;
    const auto& g=r.D[0];
    double cl=vmin(lo),ch=vmax(hi);
    double dl=max({0x1p-17,t.dmin,below(ip(lo,g)),cl});
    double dh=min({t.dmax,above(ip(hi,g)),ch});
    v vl=lo,vh=hi;
    loop(i){vl[i]-=cl;vh[i]-=ch;}
    dl=max(dl,(b(cl)+ip(vl,g)-1e-10).lo());
    dh=min(dh,(b(ch)+ip(vh,g)+1e-10).hi());
    if(dl>dh)return true;
    double pl=max(t.pmin,(1-r.P*dh).lo()),pu=min(t.pmax,(1-r.P*dl).hi());
    if(pl>pu)return true;
    b add;
    double a=ap.lo(),E=0;
    loop(i){
       int j=i+1;
       b w=r.w[j];
       double p=min(t.p[j],(w*hi[i]).hi());
       double d1=max(.5,((1-b(p))/r.sw[j]).lo());
       double d2=min(2.,((1-w*lo[i])/r.sw[j]).hi());
       if(d2<d1)return true;
       b ss=b::two(d1,d2);
       b K=adjK(ss),tk=adjL(ss);
       if((w*lo[i]).lo()>p)return true;
       b pp=b::two(max(0.,(w*lo[i]).lo()),p);
       b cb=r.c[j]*((r.B[j]+kappa*(pp-w))*K+tk*(pp/L0-w*f.ell[j]));
       add=add+cb;
       E=min(E,(r.c[j]*w/r.sw[j]/at*dk1(b(d1))).lo());
       b wu=w;
       if(lo[i]>3&&i<2&&lo[i]>hi[2]){
          double ub=(b(pos[i])*r.w[3]*power(b(hi[2])/lo[i],12,5)).hi();
          wu=b(min(w.hi(),ub));
       }
       auto atp=[&](double x){
          b B=wu*square(b(x)-1);
          double ub=B.hi();
          return b(tr[i])*x-freq(.776)*di[i]*ub;
       };
       b v1=atp(lo[i]),v2=atp(hi[i]);
       add=add+min(v1.lo(),v2.lo());
    }
    a=(ap+E).lo();
    if(a<=.01)return false;
    b tau1=tau0+E;
    b qa=tau1-square(mix0)/a;
    b discr=b(a)*max(a,(2*tau1-a).lo());
    a=max(a,qa.lo());
    b q0=axis(dl,dh,a,0),q1=axis(dl,dh,a,1);
    b M=add+min(q0.lo(),q1.lo());
    auto atd=[&](double d){
        return (h-a-kap/at)*d+(kap/at)*power(b(d),2,21);
    };
    double y=max(0.,(b(pl)*min(atd(dl).lo(),atd(dh).lo())).lo());
    if(db)printf("rank a %.4g H %.4g d=[%.4g %.4g] ax %.4g/%.4g add %.4g M %.4g b %.4g perp %.4g ",a,h.x,dl,dh,q0.lo(),q1.lo(),add.lo(),M.lo(),y,vmax(di));
    if(M.lo()<=0)return false;
    // h = y*lambda*(1-p(-y*lambda)) ; .84-h = lambda*M
    double v=0;
    if(y>0){
       double l=0,u=.8;
       for(int it=0;it<10;it++){
           double c=.5*(u+l);
           double g=(.84-c)*y/M.lo();
           if(c<g*(1-pp(-g)))l=c;else u=c;
       }
       v=(l+u)*.5;
    }
    b lift=v>0?affineG(b(v),freq(.8))+b(v)*ln(b(y)):-lf1(freq(.2));
    b exp0=freq(.84)-v;
    b dm=b::two(dl,dh);
    b rg=dm-(r.P/r.w[0])*(dm-1)*dm;
    double gr=min((b(pu)*dh/r.w[0]).hi(),rg.hi());
    if(r.P.lo()>0)gr=min(gr,(.25/(r.P*r.w[0])).hi());
    b gap=base+delta*(ln(discr)-ln(b(gr)))+
            lift+exp0*(1+ln(b(M.lo())/exp0));
    if(db)printf("log gap %.5g\n",gap.lo());
    return gap.lo()>0;
 }
};
}



