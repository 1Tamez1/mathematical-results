#pragma once
#include "geo.hh"
namespace enclosure{
inline b det3(const mat& a){
 return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
       -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
       +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
}
inline bool pd(const mat& a){
  if(!(a[0][0].lo()>0&&a[1][1].lo()>0&&a[2][2].lo()>0))return false;
  if(!((a[0][0]*a[1][1]-square(a[1][0])).lo()>0))return false;
  return det3(a).lo()>0;
}
inline bool robust(const mat& c){
  if(pd(c))return true;
  mat a;
  loop(i)a[i][i]=c[i][i].lo();
  for(int s=0;s<4;s++){
     loop(i)for(int j=0;j<i;j++)
       a[i][j]=a[j][i]=((s>>i)^(s>>j))&1?c[i][j].hi():c[i][j].lo();
     if(!pd(a))return false;
  }
  return true;
}
inline double below(const b& x){return max(0.,x.lo());}
inline double above(const b& x){return max(0.,x.hi());}
const double inf=std::numeric_limits<double>::infinity();
const b delta=freq(.08),rr0=freq(152./875),at=freq(.24),L0=freq(1.2);
inline b KP(double x){
   b d=x;
   return rr0*(d+9.5-10.5*power(d,2,21));
}
inline b DK(double x){
   b d=x;
   return rr0*(d-power(d,2,21));
}
struct Tail{
  const Region& r;
  double h=0,lin[4]{},pmin=0,pmax=0,p[4]{},maxr[4]{},dmin=0,dmax=inf;
  b ell[4],rest;
  bool ok=false;
  int phase=0; double cost=1.8;
  explicit Tail(const Region& input):r(input){
     if(!r.valid)return;
     // Pi_trial with the prescribed perturbation allowance
     phase=1;
     const mat I=id();
     if(!robust(r.Pt-(freq(.12)+r.aP0)*I)||!robust((freq(.5)-r.aP0)*I-r.Pt))return;
     phase=2;
     mat M=r.St+(rr0/at*r.c[0]*r.w[0])*r.Diam[0]-r.aS0*I;
     // Eigenvectors propose a Gram matrix for the negative correction
     m R=M.mid();eigen a(R);
     double eps=normop(M.rad())+1.e-6;
     v t{};
     loop(k)t[k]=sqrt(max(0.,eps-a.d[k]));
     mat T=mm(a.V*diag(t)),U=T*transpose(T);
     if(!robust(M+U))return;
     mat H=freq(.776)*(r.St+r.aS0*I)-U;
     h=max(0.,vmax(eigen(H.mid()).d)+normop(H.rad()))+1.e-6;
     if(!robust(b(h)*I-H))return;
     // j(S)-j(S_trial) in operator norm including the end replacement
     mat J=r.Pt*r.St+U;
     loop4(i){
         lin[i]=(delta-quad(J,r.V[i])-freq(.0033)*r.sw[i]).lo();
         ell[i]=meet(inn(r.Pi+freq(.2)*I,r.Diam[i])/at,b::two(1.33,2.92));
     }
     phase=3;
     b sm=1,st=1,sp=1;
     p[0]=1;maxr[0]=min(4.,(1/r.w[0]).hi());
     if(r.xi[0].lo()<=0)return;
     for(int i=3;i>=1;i--){
        b y=r.xi[i]/r.xi[0];
        double up=above(power(y,7,12)),dn=below(power(y,7,12));
        p[i]=min((1/b(5-i)).hi(),(b(up)/(sm+up)).hi());
        sm=sm+dn;st=st+below(power(y,7,2));sp=sp+up;
        maxr[i]=r.w[i].lo()>0?(b(p[i])/r.w[i]).hi():inf;
     }
     pmin=max(.25,(1/sp).lo());pmax=min(1.,(1/st).hi());
     dmin=below((1-b(pmax))/b(r.P.hi()));
     if(r.P.lo()>0)dmax=above((1-b(pmin))/r.P);
     rest=freq(.68)+h;
     for(int i=1;i<=3;i++){
        double d1=max(.5,((1-b(p[i]))/r.sw[i]).lo()),d2=min(2.,(1/r.sw[i]).hi());
        d1=min(d1,1.);d2=max(d2,1.);
        b k=b::two(0,max({0.,KP(d1).hi(),KP(d2).hi()}));
        b B=r.B[i]-freq(2.4)*r.w[i];
        b y=r.w[i]*ell[i];
        b a=DK(d1)*(5*b(p[i])-y),g=-DK(d2)*y;
        rest=rest+r.c[i]*(k*B+min({0.,a.lo(),g.lo()}));
     }
     ok=true;phase=4;
  }
  // affine lower bound for the correction at the omitted index
  b axis(double dl,double dh,double pl,double pu,double& slope)const{
     b B=r.B[0]+freq(2.4)*(b(pl)-r.w[0]),q=b(dl<1?pu:pl)/L0-r.w[0]*ell[0],pen=0;
     if(dl<1&&dh>1){q=b(pl)/L0-r.w[0]*ell[0];pen=(b(pu)-pl)/L0;}
     B=B.lo(); // retain both ends of q for the two different powers
     b t=10.5*B+q+b(pu)/at,A=B+q;
     double z=t.hi();
     b c0=9.5*B-pen;
     if(z>0){
        double dc=A.x>0?pow(z*sig/A.x,1/(1-sig)):1e6;
        dc=clamp(clamp(dc,dl,dh),0x1p-30,0x1p30);
        b f=power(b(dc),2,21);
        c0=c0-b(z)*freq(19./21)*f;
        A=A-b(z)*freq(2./21)*f/b(dc);
     }
     // The nonnegative fractional term, if any, can be dropped
     slope=(r.c[0]*rr0*A).lo();
     return r.c[0]*rr0*c0;
  }
  // Boxes of the three positive ratios (r_1,r_2,r_3)
  bool price(v low,v high,double dcut=inf,int db=0)const{
     double dl=max(dmin,below(ip(low,r.D[0])));
     double dh=min(dmax,dcut);
     if(vmax(high)<inf)dh=min(dh,above(ip(high,r.D[0])));
     if(dl>dh)return true;
     double pl=dh<inf?max(pmin,(1-r.P*dh).lo()):pmin;
     double pu=min(pmax,(1-r.P*dl).hi());
     if(pl>pu)return true;
     double l[4],u[4],a[4],slope;
     l[0]=(b(pl)/r.w[0]).lo();u[0]=min(maxr[0],(b(pu)/r.w[0]).hi());
     double cost_=this->cost;
     b cost=rest+axis(dl,dh,pl,pu,slope);
     loop(i){
        l[i+1]=low[i];u[i+1]=min(maxr[i+1],high[i]);
        if(r.D[0][i].lo()>0&&dh<inf)
            u[i+1]=min(u[i+1],above(b(dh)/r.D[0][i]));
        if(l[i+1]>u[i+1])return true;
     }
     loop4(i){
        double pp0=p[i];
        if(u[i]<inf)pp0=min(pp0,above(r.w[i]*u[i]));
        b ad=i?b(slope)*r.D[0][i-1]:b(0);
        a[i]=(b(lin[i])+ad-b(h)*pp0).lo();
     }
     // Any four positive prices work. The iterations are suggestions only.
     double w=cost_;
     for(int j=0;j<4;j++){
        double y=1;
        loop4(i)y*=clamp(a[i]>0?min(u[i],max(l[i],de*w/a[i])):u[i],1.e-7,1.e7);
        w=cost_*pow(y,de);
     }
     b pr=1;
     loop4(i){
         double v0=a[i]>0?min(u[i],max(l[i],de*w/a[i])):u[i];
         double vd=de*w/clamp(v0,1e-7,1.e7);
         if(a[i]>0&&v0<u[i]&&v0>l[i])vd=.98*a[i];
         if(!(vd>0&&vd<1.e12))return false;
         if(a[i]<vd&&!(u[i]<1.e30))return false;
         cost=cost+(b(a[i])-vd)*(a[i]>=vd?l[i]:u[i]);
         pr=pr*vd;
     }
     if(db)printf("lower %.5g d=[%.3g,%.3g] p=[%.5g,%.5g] slope %.4g a=[%.5g,%.5g,%.5g,%.5g]\n",cost.lo(),dl,dh,pl,pu,slope,a[0],a[1],a[2],a[3]);
     if(!(cost.lo()>0))return false;
     b L=ipow(cost/freq(.68),17)*square(pr);
     b R=ipow(b(cost_),25)*ipow(delta,8);
     return isfinite(L.lo())&&L.lo()>R.hi();
  }
  bool tails(double cap=1024,double aperture=0x1p-17,int db=0){
     if(!ok)return false;
     v l{},u{inf,inf,inf};
     loop(i){
        phase=5+i;
        if(maxr[i+1]>=cap){
           v a=l;a[i]=cap;
           if(!price(a,u,inf,db))return false;
        }
        u[i]=cap;
     }
     phase=8;
     if(!price(l,u,aperture,db))return false;
     phase=9;return true;
  }
};
}





