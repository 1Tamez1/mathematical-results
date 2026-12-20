#pragma once
#include "leaf.hh"
namespace enclosure {
inline double widen(double x){return abs(x)*0x1p-46+0x1p-970;}
struct b {
    double x=0,e=0;
    b()=default;
    b(double c,double rad=0):x(c),e(rad){}
    b(iv u){x=u.mid();e=u.rad()+widen(abs(x)+max(abs(u.l),abs(u.h)));}
    double mag()const{return abs(x)+e+widen(abs(x)+e);}
    double lo()const{return (x-e)-widen(abs(x)+e);}
    double hi()const{return (x+e)+widen(abs(x)+e);}
    static b two(double l,double h){assert(l<=h);return b(iv{l,h});}
    b operator-()const{return {-x,e};}
};
inline b freq(double x){return {x,widen(x)};}
inline b adapt(double c,double e){return {c,e+widen(abs(c)+e)};}
inline b operator+(b a,b c){return adapt(a.x+c.x,a.e+c.e);}
inline b operator-(b a,b c){return adapt(a.x-c.x,a.e+c.e);}
inline b operator*(b a,b c){return adapt(a.x*c.x,(abs(c.x)+c.e)*a.e+abs(a.x)*c.e);}
inline b reciprocal(b a){
    assert(a.lo()>0);
    return b::two(1/a.hi(),1/a.lo());
}
inline b operator/(b a,b c){return a*reciprocal(c);}
inline b root(b a){return b::two(sqrt(max(0.,a.lo())),sqrt(max(0.,a.hi())));}
inline b square(b a){return b::two(bit(max(abs(a.x)-a.e,0.)),bit(abs(a.x)+a.e));}
inline b ipow(b a,int n){
   assert(n>0);
   b u=1;
   while(n){ if(n&1)u=u*a; n>>=1; if(n)a=a*a; }
   return u;
}
// For rational powers pow() only proposes endpoints. Integer powers verify them.
inline double rootbound(double x,int p,int q,bool upper){
   assert(p>0&&q>0);
   if(x<=0)return 0;
   double floorx=p>25?0x1p-22:0x1p-50;
   if(x<floorx){
      if(!upper)return 0;
      x=floorx;
   }
   double y=pow(x,double(p)/q);
   double t=y*(upper?1.+0x1p-31:1.-0x1p-31);
   assert(t>0);
   b a=ipow(b(x),p),u=ipow(b(t),q);
   if(upper)assert(u.lo()>a.hi());else assert(u.hi()<a.lo());
   return t;
}
inline b power(b a,int p,int q){
   if(p<0)return reciprocal(power(a,-p,q));
   return b::two(rootbound(a.lo(),p,q,false),rootbound(a.hi(),p,q,true));
}
inline b mixin(b a,double d){return adapt(a.x,a.e+d);}
inline b rel(b a,double d){return mixin(a,d*a.mag());}
inline b meet(b a,b c){return b::two(max(a.lo(),c.lo()),min(a.hi(),c.hi()));}
struct vec {
  b a[3]{};b& operator[](int i){return a[i];} b operator[](int i)const{return a[i];}
  v mid()const{return v{a[0].x,a[1].x,a[2].x};}
  v rad()const{return v{a[0].e,a[1].e,a[2].e};}
};
struct mat{
  vec a[3]{};
  vec& operator[](int i){return a[i];} vec operator[](int i)const{return a[i];}
  m mid()const{return m{a[0].mid(),a[1].mid(),a[2].mid()};}
  m rad()const{return m{a[0].rad(),a[1].rad(),a[2].rad()};}
};
inline vec vv(v a){return vec{a[0],a[1],a[2]};}
inline mat mm(m a){return mat{vv(a[0]),vv(a[1]),vv(a[2])};}
inline vec operator+(vec a,vec f){loop(i)a[i]=a[i]+f[i];return a;}
inline vec operator-(vec a,vec f){loop(i)a[i]=a[i]-f[i];return a;}
inline vec operator*(vec a,b c){loop(i)a[i]=a[i]*c;return a;}
inline vec operator*(b c,vec a){return a*c;}
inline mat operator*(mat a,b c){loop(i)a[i]=c*a[i];return a;}
inline mat operator*(b c,mat a){return a*c;}
inline mat operator+(mat a,mat f){loop(i)a[i]=a[i]+f[i];return a;}
inline mat operator-(mat a,mat f){loop(i)a[i]=a[i]-f[i];return a;}
inline b dot(vec a,vec c){return a[0]*c[0]+a[1]*c[1]+a[2]*c[2];}
inline b inn(mat a,mat c){return dot(a[0],c[0])+dot(a[1],c[1])+dot(a[2],c[2]);}
inline vec operator*(mat a,vec v0){vec o;loop(i)o[i]=dot(a[i],v0);return o;}
inline mat transpose(mat a){mat o;loop(i)loop(j)o[i][j]=a[j][i];return o;}
inline mat operator*(mat a,mat c){c=transpose(c);mat o;loop(i)loop(j)o[i][j]=dot(a[i],c[j]);return o;}
inline mat sym(mat a){return .5*(a+transpose(a));}
inline mat outer(vec a,vec c){mat f;loop(i)f[i]=a[i]*c;return f;}
inline mat sq(vec x){return outer(x,x);}
inline mat meet(mat a,mat c){loop(i)loop(j)a[i][j]=meet(a[i][j],c[i][j]);return a;}
inline mat widenmat(mat a,double d){loop(i)loop(j)a[i][j]=mixin(a[i][j],d);return a;}
inline b quad(mat a,vec c){return dot(c,a*c);}
inline b ip(v a,vec c){return dot(vv(a),c);}
inline vec unitv(int k){return vv(unit(k));}
inline mat id(){return mm(eye());}

inline b bmax(b a,double bound){return b::two(max(bound,a.lo()),max(bound,a.hi()));}
inline b positive(b a){return bmax(a,0.);}
inline b bmin(b a,double bound){return b::two(min(bound,a.lo()),min(bound,a.hi()));}
}
