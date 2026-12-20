#pragma once
#include "range.hh"
namespace enclosure{
struct Region{
  int id;
  b axis0,tau,raw[4],le[4],qlin,resid[3];mat frame;
  b P,rp,w[4],rw0,sw[4],c[4],xi[4],B[4];
  vec g,z,n,wn,A[4],D[4],V[4],W,NN;
  mat Htr,RT[3],S,Pi,St,Pt,Diam[4],Z,U[4][3];
  double radS,radPi,aS0,aP0;
  double ratio[3],lc[3];
  bool valid=false;
  static constexpr double ep=.0068;
  Region(const Leaf& q){
    id=q.id;
    auto h=q.high(),l=q.low();
    b s=id<0?b::two(0,0x1p-24):b::two(l[0],h[0]),x=b::two(l[1],h[1]),y=b::two(l[2],h[2]);
    z=vec{x,(1-x)*y,(1-x)*(1-y)};
    loop(i)n[i]=root(z[i]);
    auto field=[&](int i)->b{return b(q.bound(i));};
    b Pw=field(0);
    b zero=field(1),om=field(2),rzero=field(3),c0=field(8);
    if(zero.lo()<.1)return;
    int k=0;
    for(int i=0;i<3;i++)for(int j=i;j<3;j++){
       b m=i==j? b(1):n[i]*n[j];
       St[i][j]=St[j][i]=m*field(28+k);
       Pt[i][j]=Pt[j][i]=m*field(34+k);
       Htr[i][j]=Htr[j][i]=field(40+k);
       loop(l)RT[l][i][j]=RT[l][j][i]=m*field(46+l*6+k);
       frame[i][j]=frame[j][i]=m*field(64+k);
       k++;
    }
    axis0=field(70);tau=field(71);
    loop4(k){raw[k]=field(72+k);le[k]=field(76+k);}
    raw[0]=freq(.08)+(raw[0]-freq(.08))*om;
    qlin=field(80);loop(k)resid[k]=field(81+k);
    constexpr bool trial=false;
    double erel=trial?0:.002005, exi=trial?0:.000575;
    double es=trial?0:ep, ePi=trial?0:.002,eC=trial?0:.005;
    double addzero=0;
    // Negative id is the separate end.
    if(q.id<0){
      b small(1,.001);
      Pw=b::two(0,0x1p-49);om=b(2.235,.006);
      zero=1-Pw*om;rzero=root(zero);c0=small;

      St=freq(7./15)*idmat()-freq(7./15+152./875/.24)*sq(n);
      Pt=freq(1./7)*idmat()+freq(7./19-1./7)*sq(n);
      Htr=widenmat(mat{},1.e-13);
      loop(l)RT[l]=widenmat(sym(St*sq(unitv(l))),.0005);
      addzero=.0004;
      es+=addzero;ePi+=addzero;
    }
    S=widenmat(St,es);Pi=widenmat(Pt,ePi);
    radS=norm(St.rad())+es;radPi=norm(Pt.rad())+ePi;
    aS0=es;aP0=ePi;
    loop(i){
       W[i]=field(9+i);NN[i]=field(12+i);
       if(id<0){ W[i]=b(2.235,.006); NN[i]=b(2.245,.02); }
       if(W[i].lo()<=0||NN[i].lo()<=0)return;
    }
    auto zeroP=(id<0?b::two(0,0x1p-46):field(4));
    P=rel(zeroP,erel);w[0]=mixin(zero,erel*min(zero.mag(),zeroP.mag()));
    if(w[0].lo()<=.15)return;
    rp=rel(id<0?root(zeroP):field(5),erel*.501);
    rw0=meet(rel(rzero,erel*.501),root(w[0]));
    sw[0]=P;c[0]=rel(c0,eC);
    loop(i){
       int j=i+1;
       b gf=id<0?b(1,.00004):field(15+i);
       g[i]=rel(n[i]*gf,erel*.501);
       D[0][i]=bmin(square(g[i]),1.);
       wn[i]=rp*g[i];
       w[j]=rel(id<0?Pw*W[i]*z[i]:field(18+i),erel);
       sw[j]=1-w[j];
       if(sw[j].lo()<=.25)return;
       A[j]=unitv(i);D[j]=(-w[j]/sw[j])*A[j];
       c[j]=rel(id<0?b(0,1.e-10):field(25+i),eC);
    }
    loop(i){
        int j=(i+1)%3,k0=(i+2)%3;
        D[0][i]=meet(D[0][i],1-(D[0][j]+D[0][k0]));
    }
    A[0]=(-P/w[0])*D[0];
    loop4(i){
         xi[i]=rel(id<0?(i?b(0,1e-8):b(1,1e-8)):field(21+i),exi);
         B[i]=(freq(2.32+3./19)*xi[i]-freq(2.08))/freq(.7)+freq(2.4)*(w[i]-.25);
    }
    b bd=P/(1+rw0);
    mat proj=sq(g);
    loop(i)proj[i][i]=D[0][i];
    mat J=idmat()-bd*proj;
    V[0]=(-rp)*g;Diam[0]=proj;
    loop(i){
        V[i+1]=J[i];Diam[i+1]=reciprocal(sw[i+1])*sq(J[i]);
        Z[i]=wn[i]*(unitv(i)+(bd/rw0)*proj[i]);
        U[0][i]=sym(outer((-rw0*g[i])*g,unitv(i)-proj[i]));
    }
    loop(i){
        mat Tperp=Z*(idmat()-Diam[i+1]);
        loop(j)U[i+1][j]=sym(outer((wn[i]/sw[i+1])*V[i+1],Tperp[j]));
    }
    loop(i){
       int k1=i==2?0:i+1;
       b ar,lr;
       if(i==2){
          ar=power(s,35,24)*W[i]/zero*power(z[i],5,12)*power(NN[i],-7,12);
          lr=power(s,5,2)*zero/W[i]*power(z[i],5,2)*power(NN[i],7,2);
       }else{
          // lower for ry=z_i/z_{i+1}
          b ry=b(max(z[i].lo(),0.))/b(z[k1].hi());
          ar=power(ry,5,12)*(W[i]/W[k1])*power(NN[k1]/NN[i],7,12);
          lr=power(ry,5,2)*(W[k1]/W[i])*power(NN[i]/NN[k1],7,2);
       }
       ratio[i]=clamp((ar*freq(.99832)).lo(),0.,1.);
       lc[i]=clamp(lr.lo(),0.,1.);
    }
    valid=true;
  }
  static mat idmat(){return mm(eye());}
  void center(double* p)const{
    loop4(i)p[i]=w[i].x,p[i+4]=xi[i].x,p[i+8]=c[i].x;
    loop(i)loop(j)p[12+3*i+j]=S[i][j].x,p[21+3*i+j]=Pi[i][j].x;
    loop4(i)loop(j)p[30+3*i+j]=V[i][j].x;
  }
};
}
