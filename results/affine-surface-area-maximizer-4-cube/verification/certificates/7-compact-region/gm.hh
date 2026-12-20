#pragma once
#include "middle.hh"
namespace enclosure{
inline double lodet(mat A){
    loop(i)A[i][i]=b(A[i][i].lo());
    if(A[0][0].x<=0||A[1][1].x<=0||A[2][2].x<=0)return -1;
    auto q=A[0][0]*A[1][1];
    if((q-square(A[0][1])).lo()<=0)return -1;
    b g=A[0][1],h=A[1][2],f=A[0][2];
    b out=q*A[2][2]+2*g*h*f-A[0][0]*square(h)-A[1][1]*square(f)-A[2][2]*square(g);
    if(out.lo()>0)return out.lo();
    return -1;
}
inline b logdown(double x){assert(x>0);return b(lnab(x),6e-12);}
inline b logup(double x){assert(x>0);return b(lnab(x),6e-12);}
inline double lnprice(const Fit& f){
    auto P=f.r.Pi;auto d=det3(P).lo(),g=det3(id()-P).lo();
    b cost=freq(.6)*(ln(freq(.2))+4*ln(freq(.8)));
    b rat=ln(freq(1.8));
    if(d>0&&g>0)rat=b(min(rat.hi(),(cost-freq(.2)*(logdown(d)+4*logdown(g))).hi()));
    mat H=mm(f.r.Pt.mid());
    b dlog=b(bound(pinv(H)))*f.radPi+freq(8.7)*square(b(f.radPi));
    // H and Pi both in [.12,.5] on retained tail boxes
    if(pd(H-freq(.12)*id())&&pd(freq(.5)*id()-H))
       return min(rat.hi(),(cost-logphi(H)+dlog).hi());
    return rat.hi();
}
inline bool product(const Shape& p,double cost,int dbg=0,double requested=-1){
    // Lower bound L on box by Taylor with C=-Pi
    auto& r=p.r;
    mat C=-1.*r.Pi;
    mat T=r.S+p.Tdiff;
    mat Q=-freq(.776)*sym(r.Z*r.S*transpose(r.Z));
    loop4(i){
       const auto& d=p.c.dp[i];
       Q=Q+(.5*r.c[i]*(d.ff-d.ag*inn(r.Pi,r.Diam[i])/at))*sq(r.D[i]);
    }
    b L=p.lv+lowerq(0,vec{},Q,p.h)-max(0.,requested);
    vec g=p.ld;
    if(L.lo()<=0)return false;
    b z=cost;vec prices;
    if(requested<0)loop4(i){
        double x=p.rt[i].x;
        if(!(x>0))return false;
        z=z+delta*(logup(x)+p.rt[i]/x-1);
        prices=prices+(delta/b(x))*r.A[i];
    }
    for(int k=0;k<8;k++){
        v u=p.h;loop(i)if(k>>i&1)u[i]*=-1;
        b l=L+ip(u,g);double ll=l.lo();
        if(!(ll>0))return false;
        mat X=T+combo(u,p.G);
        b full=l+trace(X);
        if(!(full.lo()>0))return false;
        mat L1=X,L2=-1.*X;
        loop(i){
             L1[i][i]=X[i][i]+l;
             L2[i][i]=X[(i+1)%3][(i+1)%3]+X[(i+2)%3][(i+2)%3]+l;
        }
        double d1=lodet(L1),d2=lodet(L2);
        if(!(d1>0&&d2>0))return false;
        if(requested>=0)continue;
        b gc=64*logdown(ll)+16*logdown(d1)+4*logdown(d2)+logdown(full.lo());
        double gap=(gc/125-z-ip(u,prices)).lo();
        if(dbg)printf("gm l %g d1 %g d2 %g z %g gc/125 %g gap %g\n",ll,d1,d2,z.x,gc.x/125,gap);
        if(!(gap>0))return false;
    }
    return true;
}
}







