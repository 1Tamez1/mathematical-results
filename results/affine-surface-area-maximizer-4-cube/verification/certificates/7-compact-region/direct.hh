#pragma once
#include "cap.hh"
namespace enclosure{
// Log bound on optimized determinant for eigenvalue lower list and affine lower constant.
inline bool cone(double l,v eig,b price,int db=0){
    b m=l;
    loop(i)if(eig[i]<0)m=m+eig[i];
    if(m.lo()<=0)return false;
    if(logdown(m.lo()).lo()>price.hi())return true;
    double sc=max(m.lo(),l+.2*sum(eig));
    for(int k=0;k<6;k++){
        v r=eig/sc;
        v y=pp(r);
        double g=l+dot(y,eig)-sc,der=1;
        loop(i)der-=bit(r[i])/(.2/bit(y[i])+.8/bit(1-y[i]));
        double s2=sc+g/max(.25,der);
        sc=clamp(s2,m.lo(),max(l+sum(ab(eig)),2*m.lo()));
    }
    if(!isfinite(sc)||sc<1e-10)return false;
    // family Y minimization at sc. Compare actual minimizer with the bound in the text
    b lo=b(l)-sc+b(sc)*(ln(b(sc))-price);
    b f=freq(.2)*(ln(freq(.2))+4*ln(freq(.8)));
    b W=b(l)-sc;
    loop(i){
        b w=b(eig[i])/sc;
        b y=(w.x>=0?freq(.4)/(1+w+root(square(w+freq(.6))+freq(.64))):1-freq(1.6)/(1-w+root(square(w+freq(.6))+freq(.64))));
        if(y.lo()<=0||y.hi()>=1)return false;
        b yy=b(eig[i])*y;
        lo=lo+yy+b(sc)*(f-freq(.2)*(ln(y)+4*ln(1-y)));
        W=W+yy;
    }
    if(!(W.hi()<m.lo()))return false;
    b result=lo-square(W)/(2*m-max(W.hi(),0.));
    if(db)printf("cone l %.4g e=[%.4g %.4g %.4g] m %.4g sc %.4g gap %.4g\n",l,eig[0],eig[1],eig[2],m.lo(),sc,result.lo());
    return result.lo()>0;
}
inline b adjK(b d){
   if(!(d.lo()>0))return b(0,1.e20);
   double dl=d.lo(),dh=d.hi();
   b l=KP(dl),h=KP(dh);
   return b::two(max(0.,dl>=1?l.lo():dh<=1?h.lo():0.),max({0.,l.hi(),h.hi()}));
}
inline b adjL(b d){
    if(d.lo()>=.08)return b::two(DK(d.lo()).lo(),DK(d.hi()).hi());
    return rr0*(d-power(d,2,21));
}
struct Direct{
   const Fit& f;
   const Region& r;
   const Tail& t;
   double price;
   b maxS;
   mat D,P,K;
   bool good=false;
   Direct(const Fit& ff,const Tail& tt,double pr):f(ff),r(f.r),t(tt),price(pr){
     if(!f.good||!t.ok||f.radS>.28)return;
     mat eye1=id();
     auto bds=r.P/(1+r.rw0)/r.rw0;
     P=r.Diam[0];
     mat J=eye1+bds*P;
     D=sym(J*(r.St-r.aS0*eye1)*J);
     K=sym(r.Z*(r.St+r.aS0*eye1)*transpose(r.Z));
     double mx=vmax(eigen(r.St.mid()).d)+f.radS+1.e-6;
     maxS=robust((b(mx)-r.aS0)*eye1-r.St)?max(0.,mx):1.2;
     good=true;
   }
   bool check(v lo,v hi,int db=0)const{
      if(!good)return false;
      const auto& g=r.D[0];
      double dl=max({0x1p-17,t.dmin,below(ip(lo,g)),vmin(lo)});
      double dh=min({t.dmax,above(ip(hi,g)),vmax(hi)});
      if(dl>dh)return true;
      double pl=max(t.pmin,(1-r.P*dh).lo()),pu=min(t.pmax,(1-r.P*dl).hi());
      if(pl>pu)return true;
      b d=b::two(dl,dh);
      if(vmin(hi)<=0)return true;
      b r0a=b::two(pl,pu)/r.w[0],r0b=1+(r.P/r.w[0])*(1-d);
      if(r0a.hi()<r0b.lo()||r0a.lo()>r0b.hi())return true;
      b r0=meet(r0a,r0b);
      if(r0.lo()<=0)return false;
      b L=freq(.68)+r0*f.lin[0];
      mat Q=D;
      vec du;
      b z0=0,rs=r0.hi();
      for(int k=0;k<3;k++){
          int j=k+1;
          b w=r.w[j];
          b p=b::two(lo[k],hi[k]);
          b db0=1-(w/r.sw[j])*(p-1);
          double al=max(.5,db0.lo());
          double ah=min(2.,db0.hi());
          if(al>ah)return true;
          b di=b::two(al,ah),z0i=w*p;
          if(z0i.lo()>1||z0i.hi()<0)return true;
          b ub=b::two(max(0.,z0i.lo()),min(1.,z0i.hi()));
          b B=r.B[j]+kappa*w*(p-1);
          b val=B*adjK(di)+adjL(di)*(ub/L0-w*f.ell[j]);
          L=L+p*f.lin[j]+r.c[j]*val;
          Q[k][k]=Q[k][k]+(r.c[j]/at*w/r.sw[j]*dk1(b(al))).lo();
          du[k]=p-1;
          rs=rs*hi[k];
          z0=z0+w*square(du[k]);
      }
      z0=z0+r.w[0]*square(r0-1);
      b B=r.B[0]+kappa*r.P*(1-d);
      b zt=b::two(pl,pu)/L0-r.w[0]*f.ell[0];
      b mark=min(quad(K,du).hi(),(maxS*z0).hi());
      b K0=adjK(d),T0=adjL(d);
      L=L-freq(.776)*mark+r.c[0]*(B*K0+T0*zt);
      if(db)printf("direct dl %.4g dh %.4g r0[%.4g,%.4g] L %.4g charge %.4g ",dl,dh,r0.lo(),r0.hi(),L.lo(),mark.x);
      if(!(L.lo()>0&&rs.lo()>0))return false;
      // Seek negative and positive eigenvalue lower bounds
      b y0=(r.c[0]*dk1(b(dl))/at).lo();
      b shift=(r.P/pu).lo();
      // if no eigenvalue exceeds -L can stop
      double m=L.lo();
      auto pos=[&](double v){
          mat H=Q+(y0+v*shift)*P;
          loop(i)H[i][i]=H[i][i]+b(v)/hi[i];return robust(H);
      };
      if(!pos(m))return false;
      double a=0,b0=m;
      if(pos(0))b0=0;
      else for(int i=0;i<5;i++){
          double c=.5*(a+b0);
          if(pos(c))b0=c;else a=c;
      }
      // Positive eigenvalues via a fixed minor of Q+y0P
      mat H=Q+y0*P;
      v lower{-b0,-b0,-b0};
      double best=-2*m;
      for(int i=0;i<3;i++)for(int j=0;j<i;j++){
          b A=H[i][i].lo(),B=H[j][j].lo(),E=H[i][j].mag();
          b C=.5*(A+B-root(square(A-B)+4*square(E)));
          b den=1+(r.w[i+1]*hi[i]+r.w[j+1]*hi[j])/pl;
          if(C.lo()>=0){
              double e1=(C*lo[i]/den).lo(),e2=(C*lo[j]/den).lo();
              if(e1+e2>best){
                 lower[0]=max(e1,e2);lower[1]=min(e1,e2);best=e1+e2;
              }
          }
      }
      loop(i)if(H[i][i].lo()>0){
          double e=(b(H[i][i].lo())*lo[i]/(1+r.w[i+1]*hi[i]/pl)).lo();
          lower[0]=max(lower[0],e);
      }
      if(lower[1]<0){
         for(int it=0;it<4;it++){
           double c=b0*(.2+.2*it);
           mat V=Q+(y0+c*shift)*P;
           loop(i)V[i][i]=V[i][i]+b(c)/hi[i];
           bool pass=false;
           loop(i)for(int j=0;j<i;j++)if(V[i][i].lo()>0&&(V[i][i]*V[j][j]-square(V[i][j])).lo()>0)pass=true;
           if(pass){lower[1]=-c;lower[0]=max(lower[0],-c);break;}
         }
      }
      if(db)printf("ev %.4g/%.4g/%.4g ",lower[0],lower[1],lower[2]);
      return cone(m,lower,b(price)+delta*ln(rs),db);
   }
};
}






