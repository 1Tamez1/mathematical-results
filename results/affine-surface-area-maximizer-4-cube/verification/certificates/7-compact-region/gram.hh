#pragma once
#include "gm.hh"
namespace enclosure{
struct Loss{
   b q;vec g;mat Q;
   Loss(b l0,vec l1,mat l2):q(l0),g(l1),Q(l2){}
   Loss(mat V,const mat *M,const mat& P,const mat& R){
      mat H=P*V*R;q=inn(V,H);g=2*dirprod(H,M);
      loop(i){
         mat H1=P*M[i]*R;
         for(int j=0;j<=i;j++) Q[i][j]=Q[j][i]=inn(M[j],H1);
      }
   }
   Loss times(b k)const{return Loss(k*q,k*g,k*Q);}
   double estimate(v h)const{return (q+var0(g,h)+var2(Q,h)).hi();}
};
inline mat jrad(mat R){
   mat d=R-freq(.2)*id();
   return .25*R*(id()-R)*invs(d*d+freq(.16)*id());
}
inline bool lowerdiag(mat A,const mat* M,v h,mat& out){
    loop(k)loop(i)loop(j)A[i][j]=mixin(A[i][j],bigger(h[k]*M[k][i][j].mag()));
    v t;loop(i){if(A[i][i].lo()<=0)return false;t[i]=1/sqrt(A[i][i].x);}
    loop(i){
       b r=A[i][i];loop(j)if(i!=j)r=r-b(A[i][j].mag())*t[j]/t[i];
       if(r.lo()<=0)return false;
       out[i][i]=reciprocal(b(r.lo()));
    }
    return true;
}
}







