#pragma once
#include "bounds.hh"
namespace enclosure{
struct Curvature{
    const Fit& f;
    Deriv dp[4];
    mat Dc[4];
    Curvature(const Fit& a):f(a){}
    bool boxes(v u,v h){
        const Region& r=f.r;
        loop4(i){
             auto d=r.D[i];double dh=var0(d,h);
             b x=ip(u,d)+zz(dh);
             if(!i){
                x=meet(x,b::two((b(vmin(u))-vmax(h)).lo(),(b(vmax(u))+vmax(h)).hi()));
                x=meet(x,ip(u+v{1,1,1},d)-1+zz(dh+1e-10));
             }
             dp[i]=Deriv(x,r.w[i],r.sw[i],r.B[i],f.ell[i]);
             if(!dp[i].ok)return false;
             Dc[i]=combo(u,r.U[i]);
        }
        return true;
    }
    mat Q2(mat C,bool zero)const{
        const Region& r=f.r;
        mat Q=f.H-sym(r.Z*r.S*C*transpose(r.Z));
        mat Y=(C+r.Pi)*reciprocal(at);
        loop4(i){
            const auto& a=dp[i];vec d=r.D[i];
            b coeff=a.ff+a.ag*inn(C,r.Diam[i])/at;
            if(!zero)coeff=coeff-a.al*inn(Y,Dc[i]);
            vec y=dirprod(Y,r.U[i]);
            Q=Q+r.c[i]*(.5*coeff*sq(d)-a.af*sym(outer(d,y)));
        }
        return Q;
    }
    void secant(v h,const mat* J,mat* G,bool zero)const{
        const Region& r=f.r;
        vec e;
        loop(i)e[i]=zz(h[i]);
        vec z=transpose(r.Z)*e;
        loop(k){
            auto y=r.Z[k];
            G[k]=J[k]-.5*sym(r.S*(outer(y,z)+outer(z,y)));
        }
        loop4(i){
            const auto& a=dp[i];vec d=r.D[i];
            b dh=dot(d,e);mat De=combo(h,r.U[i]);
            loop(k)loop(j){
               b q;
               loop(l)q=q+h[l]*b(r.U[i][l][k][j].mag());
               De[k][j]=zz(q.hi());
            }
            mat R=a.ag*r.Diam[i];
            if(!zero)R=R-a.al*Dc[i];
            b scale=.5*r.c[i]/at;
            R=dh*R-a.af*De;
            loop(k)G[k]=G[k]+scale*(d[k]*R-a.af*dh*r.U[i][k]);
        }
    }
};
struct Near {
 const Fit& f;
 mat J[3];
 v slope{};
 mat KB[3],HB[3],CC;
 b rcost;
 bool good=false;
 double maxr=0;
 int failed=0;
 Near(const Fit& base):f(base){
      const auto& r=f.r;
      if(!f.good||f.mzero.x<=0)return;
      loop(k)J[k]=f.ST[k];
      loop4(i){
          b x=r.c[i]*r.w[i]*kpp0/at;
          loop(k)J[k]=J[k]+(x*r.D[i][k])*r.Diam[i];
      }
      vec g=f.os+dirprod(f.C0,J);
      slope=g.mid()/max(.25,1+inn(f.C0.mid(),r.S.mid()));
      mat P=mm(r.Pt.mid());
      mat R=invs(P),L=invs(id()-P);
      mat S0=freq(.2)*R-freq(.8)*L;
      mat d=P-freq(.2)*id();
      CC=d*P*(id()-P)*invs(d*d+freq(.16)*id());
      b er=(b(f.radS)+bound(S0-mm(r.St.mid())));
      if(!(er.hi()<.5))return;
      rcost=1/ipow(1-b(2.5/16)*er,16);
      eigen E(P.mid());
      loop(k){
         m H=tran(E.V)*(J[k].mid()-slope[k]*r.S.mid())*E.V;
         loop(i)loop(j)H[i][j]/=.2/(E.d[i]*E.d[j])+.8/((1-E.d[i])*(1-E.d[j]));
         KB[k]=mm(sym(E.V*H*tran(E.V)));
         HB[k]=freq(.2)*R*KB[k]*R+freq(.8)*L*KB[k]*L;
      }
      good=true;
 }
 bool check(v h,int db=0){
      failed=0;
      if(!good)return false;
      const auto& r=f.r;
      double hs=var0(vv(slope),h);
      if(hs>=.55)return false;
      double sx=(1+b(hs)).hi(),sl=(1-b(hs)).lo();
      Curvature c(f);
      if(!c.boxes(v{},h))return false;
      mat G[3];c.secant(h,J,G,true);
      // affine minimum m
      mat C=.5*id()-r.Pi;
      mat Qm=c.Q2(C,true);
      vec gm=f.os+dirprod(C,J);
      auto A0=gram(G);
      double mlo=(b(lowerq(f.mzero,gm,Qm,h))-freq(.866026)*root(b(var2(A0,h)))).lo();
      if(db)printf("m0=%g m=%g hs=%g ",f.mzero.x,mlo,hs);
      failed=1;
      if(mlo<=0)return false;
      vec ds=vv(slope);
      loop(k)G[k]=G[k]-ds[k]*r.S;
      mat A=gram(G);
      vec gw=f.os+dirprod(CC,J)-(1+inn(CC,r.S))*ds;
      loop(k)gw[k]=mixin(gw[k],(b(f.CostP)*bound(G[k])).hi());
      mat Qw=c.Q2(CC,true);
      mat wloss=freq(.3125)/b(sl)*A;
      double wup=upperq(0,gw,Qw,h);
      if(db)printf("w=%g gw=%g error=%g ",wup,norm(gw.mid()),norm(gw.rad()));
      failed=2;if(wup>=mlo)return false;
      b cost=reciprocal(2*b(mlo)-max(0.,wup));
      mat Q=c.Q2(mat{},true);
      // Exact log entropy at (1,1) with the rational lower bound
      loop4(i){
           b x=1+b(var0(r.A[i],h));
           b coef=(7*b(sx)+8*x)/(3*(square(b(sx))+6*b(sx)*x+3*square(x)));
           Q=Q+delta*coef*sq(r.A[i]-ds);
      }
      b coef=(7*b(sx)+8)/(3*(square(b(sx))+6*b(sx)+3));
      Q=Q+freq(.68)*coef*sq(ds);
      // W is enclosed by an interval linear functional of u
      auto U=Qw-wloss;
      loop(i){
         b d;
         loop(j)d=d+h[j]*b(max(U[i][j].mag(),Qw[i][j].mag()));
         gw[i]=mixin(gw[i],d.hi());
      }
      Q=Q-cost*sq(gw);
      failed=3;
      if(db){
          printf("Qlow est=%g Qmid est=%g\n",vmin(eigen(Q.mid()-diag(Q.rad()*v{1,1,1})).d),vmin(eigen(Q.mid()).d));
          if(db>1)loop(i){loop(j)printf("%9.5g(%8.4g) ",Q[i][j].x,Q[i][j].e);puts("");}
      }
      if(robust(Q-freq(.145)/b(sl)*A))return true;
      b z=freq(2.5)*root(b(var2(A,h)))/sl;
      if(z.hi()>=2.95)return false;
      mat diff[3];loop(k)diff[k]=G[k]-HB[k];
      mat X=freq(.29)*gram(diff);
      loop(i)loop(j)if(i>=j){
         b d=inn(KB[i],G[j])+inn(KB[j],G[i])-inn(KB[i],HB[j]);
         X[i][j]=X[j][i]=X[i][j]+d;
      }
      X=(.5*rcost/(b(sl)*(1-z/3)))*X;
      if(db)printf("extra eta %.4g Qlow est %g\n",z.hi(),vmin(eigen((Q-X).mid()-diag((Q-X).rad()*v{1,1,1})).d));
      return robust(Q-X);
 }
};
}




