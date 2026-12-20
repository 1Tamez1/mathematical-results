#pragma once
#include "mover.hh"
namespace enclosure{
struct Cap {
 const Tail& t;
 const Region& r;
 double lin[4]{},h=0,u=0,gam=0;
 bool ok=false;
 b base;
 explicit Cap(const Tail& p):t(p),r(p.r){
     if(!p.ok||r.P.hi()>.5)return;
     // Keep a positive projected part, paying only on the radial line.
     auto test=[&](double k0,double u0){
        mat A=r.St-(r.aS0+k0)*id()+(rr0/at*r.c[0]*r.w[0]+u0+k0)*r.Diam[0];
        return robust(A);
     };
     gam=.385;
     if(!test(gam,.75)){gam=.18;if(!test(gam,.75))return;}
     double bot=0;u=.75;
     for(int k=0;k<8;k++){
        double m=(bot+u)*.5;
        if(test(gam,m))u=m;else bot=m;
     }
     mat H=freq(.776)*(r.St+r.aS0*id());
     h=max(0.,vmax(eigen(H.mid()).d)+normop(H.rad()))+1.e-6;
     if(!robust(b(h)*id()-H))return;
     base=t.rest-t.h+h;
     mat J=r.Pt*r.St;
     loop4(i)lin[i]=(delta-quad(J,r.V[i])-freq(.0033)*r.sw[i]).lo();
     ok=true;
 }
 // max of (f(y)/f(.2))^25/(v+gamma y)^2
 static b costfactor(double v,double g){
    assert(v>=0&&g>0);
    b c0=freq(.12)*g-v;
    b d=root(square(c0)+freq(.736)*v*g); // 4 * .2 * .92
    b y=c0.x>=0?(c0+d)/(freq(1.84)*g):(freq(.4)*v)/(d-c0);
    assert(y.lo()>0 && y.hi()<1);
    return ipow(5*y,5)*ipow(1.25*(1-y),20)/square(v+g*y);
 }
 bool check(v low,v high,int db=0)const{
     if(!ok)return false;
     double dl=max({0x1p-17,t.dmin,below(ip(low,r.D[0]))});
     double dh=min(t.dmax,above(ip(high,r.D[0])));
     if(dl>dh)return true;
     if(dl>1.5&&vmax(high)<6)return false;
     double pl=max(t.pmin,(1-r.P*dh).lo());
     double pu=min(t.pmax,(1-r.P*dl).hi());
     if(pl>pu)return true;
     double g=(b(pl)*gam).lo();
     double l[4],m[4],a[4],slope;
     l[0]=(b(pl)/r.w[0]).lo();m[0]=min(t.maxr[0],(b(pu)/r.w[0]).hi());
     b cost=base+t.axis(dl,dh,pl,pu,slope);
     b add=b(slope)-b(u)*pu/r.w[0]-freq(.2)*g;
     a[0]=(b(lin[0])-b(h)*pu).lo();
     loop(i){
        l[i+1]=low[i];m[i+1]=min(t.maxr[i+1],high[i]);
        if(r.D[0][i].lo()>0)
            m[i+1]=min(m[i+1],above(b(dh)/r.D[0][i]));
        if(l[i+1]>m[i+1])return true;
        double pp0=min(t.p[i+1],above(r.w[i+1]*m[i+1]));
        a[i+1]=(b(lin[i+1])+add*r.D[0][i]-b(h)*pp0).lo();
     }
     double w=t.cost;
     double v0[4]{};
     // Any b_i>=0 with b0>0 work. The prices below are proposals.
     for(int k=0;k<3;k++){
        double f=1;
        loop4(i){
           double g0=i?g:0;
           double lo=max(1e-10,l[i]),hi=max(lo,m[i]);
           double a1=w*de/hi-g0*pp(g0*hi/w);
           double a2=w*de/lo-g0*pp(g0*lo/w);
           double z=max(i?0.:1e-10,max(a1,min(a[i],a2)));
           if(z<1e-10&&i)z=0;
           v0[i]=z;
           double b0=.12*g0-z;
           double y=g0?(b0>=0?(sqrt(b0*b0+.736*z*g0)+b0)/(1.84*g0):.4*z/(sqrt(b0*b0+.736*z*g0)-b0)):.2;
           double x=w*de/(z+g0*y);
           f*=clamp(x,lo,hi)*pow(y/.2,2.5)*pow((1-y)/.8,10);
        }
        w=t.cost*pow(f,de);
     }
     loop4(i)cost=cost+(b(a[i])-v0[i])*(a[i]>=v0[i]?l[i]:m[i]);
     if(db)printf("cap g=%.4g u=%.4g d=[%.4g,%.4g] cost %.4g ",g,u,dl,dh,cost.lo());
     if(!(cost.lo()>0))return false;
     b L=ipow(cost/freq(.68),17)*square(b(v0[0]));
     b R=ipow(b(t.cost),25)*ipow(delta,8);
     loop(i)R=R*costfactor(v0[i+1],g);
     if(db)printf("log gap %.4g\n",log(L.lo()/R.hi())/25);
     return isfinite(L.lo())&&isfinite(R.hi())&&L.lo()>R.hi();
 }
};
}







