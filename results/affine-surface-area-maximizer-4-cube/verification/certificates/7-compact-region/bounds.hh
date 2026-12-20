#pragma once
#include "tail.hh"
namespace enclosure{
inline b trace(const mat& a){return a[0][0]+a[1][1]+a[2][2];}
inline b invdet(const mat& a){return reciprocal(det3(a));}
inline mat invs(const mat& a){
    b q=invdet(a);mat r{};
    loop(i)loop(j)if(i<=j){
        int p=(i+1)%3,k=(i+2)%3,h=(j+1)%3,l=(j+2)%3;
        r[i][j]=r[j][i]=q*(a[h][p]*a[l][k]-a[h][k]*a[l][p]);
    }
    return r;
}
inline double bigger(double x){return x+widen(x);}
// Floor for the square root of the absolute errors of subnormal squares.
inline double len(v a){return max(0x1p-460,bigger(sqrt(dot(a,a))));}
inline double len(m a){return max(0x1p-460,bigger(sqrt(inn(a,a))));}
inline v mag(vec a){v d;loop(i)d[i]=a[i].mag();return d;}
inline m mag(mat a){m d;loop(i)d[i]=mag(a[i]);return d;}
inline double bound(mat a){return len(mag(a));}
inline b zz(double d){return b(0,d);}
inline mat combo(v u,const mat* a){return u[0]*a[0]+u[1]*a[1]+u[2]*a[2];}
inline vec dirprod(mat a,const mat* g){return vec{inn(a,g[0]),inn(a,g[1]),inn(a,g[2])};}
inline mat gram(const mat* a){
    mat q;
    loop(i)loop(j)if(i>=j)q[i][j]=q[j][i]=inn(a[i],a[j]);
    return q;
}
inline double var0(vec g,v h){return bigger(dot(mag(g),h));}
inline double var2(mat Q,v h){return bigger(quad(mag(Q),h));}
inline double minbox(b q,vec g,const mat& Q,v h){
    loop(i){
       b d=b(Q[i][i].lo())*h[i];loop(j)if(j!=i)d=d-b(Q[i][j].mag())*h[j];
       double k=d.lo(),f=g[i].mag();
       q=q+(2*k>f? -(b(f)*f)/b(4*k):b(k)-f)*h[i];
    }
    return q.lo();
}
inline double lowerq(b q,vec g,const mat& Q,v h){return minbox(q,g,Q,h);}
inline double upperq(b q,vec g,const mat& Q,v h){return -minbox(-q,g,-1.*Q,h);}
// Lower bound trace of negative part at a point or on interval data.
inline double trmin(const mat& S){
    eigen a(S.mid());
    double e=normop(S.rad())+1.e-8;
    v t;loop(k)t[k]=sqrt(max(0.,e-a.d[k]));
    mat L=mm(a.V*diag(t)),U=L*transpose(L);
    if(robust(S+U))return -trace(U).hi();
    return -(freq(1.733)*bound(S)).hi();
}
const b kappa=freq(2.4),sigma=freq(2./21),kpp0=rr0*(1-sigma);
inline b dk1(b d){return rr0*(1-power(d,-19,21));}
inline b dk2(b d){return kpp0*power(d,-40,21);}
inline b pickbound(double x,double y){return b::two(min(x,y),max(x,y));}
struct Deriv{
    b af,al,ag,ff;
    bool ok=false;
    // a(b)=barw K', l(b)=barw d K', f=B K−s b d K' ell, d=1+b
    Deriv(){}
    Deriv(b x,b w,b s,b B,b ell){
         b d=1+x;
         if(!(d.lo()>0))return;
         b t=power(d,-19,21),kp=rr0*(1-t),kpp=kpp0*t/d,kppp=(sigma-2)*kpp/d;
         b lp=rr0*(1-sigma*t);
         af=kpp-s*lp;                         // a'
         al=kppp-s*sigma*kpp;                 // a''
         ag=sigma*(w-s*x)*kpp-2*s*lp;         // l''
         ff=(B-s*x*(kappa+sigma*ell))*kpp-2*s*(kappa*kp+ell*lp);
         ok=true;
    }
};
// Correlated slopes in each panel coordinate for a scalar Bernstein table
struct Centered {
   b c[4];
   Centered(const Tab& t) {
      auto a=t.D;
      const int jump[3]={a[1]*a[2],a[2],1};
      const double scale=1./Tab::unit;
      v d;
      loop(k){
         double val=0;
         for(int s=0;s<8;s++){
             int j=0;loop(l)if((s>>l)&1)j+=jump[l]*(a[l]-1);
             val+=((s>>k)&1?1.:-1.)*t.t[j];
         }
         d[k]=val*(scale/8.);
         c[1+k]=b(d[k]);
      }
      double z[3][19];
      loop(k)for(int j=0;j<a[k];j++)z[k][j]=a[k]==1?0.:d[k]*(2.*j/(a[k]-1)-1);
      double lo=1e9,hi=-1e9;int index=0;
      for(int i=0;i<a[0];i++)for(int j=0;j<a[1];j++)for(int k=0;k<a[2];k++){
          double e=t.t[index++]*scale-z[0][i]-z[1][j]-z[2][k];
          lo=min(lo,e);hi=max(hi,e);
      }
      c[0]=b::two(lo-t.e*scale-1e-10,hi+t.e*scale+1e-10);
   }
};
inline b raw_error(const Region& r,int i){
    b dw=freq(.00202)*b(min(r.w[i].hi(),r.sw[i].hi()));
    b ha=freq(.2)*r.sw[i]+r.raw[i]-delta;
    return freq(.2)*dw+freq(.00201)*ha.mag();
}
struct Fit {
   const Region& r;
   b ell[4],mzero,lin[4];
   mat Lmat;
   vec Lgrad;
   mat ST[3],H,C0;vec os,zzf;
   double dH=.0193;mat HC[4];bool centers=false;
   void center_fields(const Leaf& q){
      if(!good||q.id<0)return;
      int k=40;
      loop(i)for(int j=i;j<3;j++){
          Centered t(q.fields[k++]);loop4(n)HC[n][i][j]=HC[n][j][i]=t.c[n];
      }
      centers=true;
   }
   b core(vec u) const {
      b z=quad(r.Htr,u);
      if(!centers)return z;
      b a=quad(HC[0],u);
      loop(i)a=mixin(a,quad(HC[i+1],u).mag());
      return meet(z,a);
   }
   bool good=false;
   double radS,radPi,CostP;
   Fit(const Region& input):r(input){
       if(!r.valid)return;
       const auto I=id();
       radS=(b(len(r.St.rad()))+r.aS0).hi();radPi=(b(len(r.Pt.rad()))+r.aP0).hi();
       if(radS>.6||radPi>.2)return;
       mat pi0=mm(r.Pt.mid());
       if(!pd(pi0)||!pd(I-pi0))return;
       mat d0=pi0-freq(.2)*I;
       mat P=d0*d0+freq(.16)*I;
       if(!pd(P))return;
       mat c0=d0*pi0*(I-pi0)*invs(P);
       // |(j' o slope - id)'| <= 1.8 on [0,1].
       CostP=(freq(1.8)*radPi).hi();
       C0=widenmat(c0,CostP);
       loop4(i){
          ell[i]=meet(inn(r.Pi+freq(.2)*I,r.Diam[i])/at,b::two(1.33,2.92));
          mat st=sym(r.S*sq(r.V[i]));
          loop(k)ST[k]=ST[k]+r.A[i][k]*st;
          os=os+delta*r.A[i];
       }
       mat J0=r.Pt*r.St;
       loop4(i){
          lin[i]=delta-mixin(quad(J0,r.V[i]),(freq(.0024)*r.sw[i]).hi());
          b wi=r.w[i];
          b dw=i?freq(.0052)*root(wi*r.P)/(1+r.rw0):freq(.0042)*r.P;
          b er=raw_error(r,i);
          lin[i]=meet(lin[i],mixin(r.raw[i],er.hi()));
          b dd=i?(dw+freq(.00202)*wi)/r.sw[i]:b(.00102);
          ell[i]=meet(ell[i],mixin(r.le[i],((freq(.002)+.5*dd)/at).hi()));
          Lgrad=Lgrad+lin[i]*r.A[i];
       }
       Lmat=sym(r.Z*r.S*transpose(r.Z));
       mat j=widenmat(J0,.0033);
       H=-1.*sym(r.Z*(j+freq(.776)*r.S)*transpose(r.Z));

       b ue=freq(.00146)+freq(.00101)/r.rw0;
       b ha=b(.00241)+freq(.776)*freq(.00681);
       b hnorm=bound(j+freq(.776)*r.S);
       dH=min(dH,(freq(1.0071)*(ha*square(1+ue)+hnorm*ue*(2+ue))).hi());
       loop(i){
          b wi=r.w[i+1];
          zzf[i]=root(wi*(1+wi/r.w[0]));
          b dw=freq(.0052)*root(wi*r.P)/(1+r.rw0)+freq(.0042)*r.P*wi/r.w[0];
          b width=freq(.0068)*(r.sw[i+1]+r.P*wi/r.w[0])+freq(1.2)*dw;
          ST[i]=meet(ST[i],widenmat(r.RT[i],width.hi()));
       }
       loop(i)loop(k) H[i][k]=meet(H[i][k],mixin(r.Htr[i][k],(b(dH)*zzf[i]*zzf[k]).hi()));
       // m at equality, Lipschitz for sum of the three spectral terms
       mat Sc=mm(r.St.mid());

       if(!pd(pi0)||!pd(I-pi0))return;
       mat Sc2=freq(.2)*invs(pi0)-freq(.8)*invs(I-pi0);
       b loss2=freq(1.386)*(b(radS)+bound(Sc-Sc2));
       b m1=1-trace(pi0*Sc2)+trmin(Sc2)-loss2;
       b m2=1-trace(j)+trmin(Sc)-freq(1.733)*radS;
       mzero=max(m1.lo(),m2.lo());
       good=true;
   }
};
}

