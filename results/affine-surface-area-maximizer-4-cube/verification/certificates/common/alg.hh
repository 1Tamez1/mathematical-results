#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <limits>
#include <cassert>
#include <vector>
using namespace std;
using f64=double;
#define loop(i) for (int i=0;i<3;i++)
#define loop4(i) for (int i=0;i<4;i++)
struct v {double a[3]{}; double& operator[](int i){return a[i];} double operator[](int i)const{return a[i];}};
struct m {v a[3]{};v& operator[](int i){return a[i];} v operator[](int i)const{return a[i];}};
inline v operator+(v a,v b){loop(i)a[i]+=b[i];return a;}
inline v operator-(v a,v b){loop(i)a[i]-=b[i];return a;}
inline v operator*(v a,double b){loop(i)a[i]*=b;return a;}
inline v operator*(double b,v a){return a*b;}
inline v operator/(v a,double b){return a*(1/b);}
inline v operator*(v a,v b){loop(i)a[i]*=b[i];return a;}
inline v ab(v a){loop(i)a[i]=fabs(a[i]);return a;}
inline double sum(v a){return a[0]+a[1]+a[2];}
inline double dot(v a,v b){return sum(a*b);}
inline double norm(v a){return sqrt(dot(a,a));}
inline double vmax(v a){return max({a[0],a[1],a[2]});}
inline double vmin(v a){return min({a[0],a[1],a[2]});}
inline v unit(int i){v a;a[i]=1;return a;}
inline m diag(v a){m r;loop(i)r[i][i]=a[i];return r;}
inline m eye(double k=1){return diag({k,k,k});}
inline m operator+(m a,m b){loop(i)a[i]=a[i]+b[i];return a;}
inline m operator-(m a,m b){loop(i)a[i]=a[i]-b[i];return a;}
inline m operator*(m a,double b){loop(i)a[i]=a[i]*b;return a;}
inline m operator*(double b,m a){return a*b;}
inline m operator/(m a,double b){return a*(1/b);}
inline m ab(m a){loop(i)a[i]=ab(a[i]);return a;}
inline double inn(m a,m b){double s=0;loop(i)s+=dot(a[i],b[i]);return s;}
inline double norm(m a){return sqrt(inn(a,a));}
inline m outer(v a,v b){m r;loop(i)r[i]=a[i]*b;return r;}
inline m sq(v a){return outer(a,a);}
inline v operator*(m a,v b){v r;loop(i)r[i]=dot(a[i],b);return r;}
inline m tran(m a){m r;loop(i)loop(j)r[i][j]=a[j][i];return r;}
inline m sym(m a){return .5*(a+tran(a));}
inline m operator*(m a,m b){m r;loop(i)loop(j)loop(k)r[i][j]+=a[i][k]*b[k][j];return r;}
inline double tr(m a){return a[0][0]+a[1][1]+a[2][2];}
inline v d3(m a){return v{a[0][0],a[1][1],a[2][2]};}
inline double quad(m a,v x){return dot(x,a*x);}
inline double normop(m a){return min(norm(a),max({sum(ab(a[0])),sum(ab(a[1])),sum(ab(a[2]))}));}
inline double f(double q){return .2*log(q)+.8*log1p(-q);}
inline double pp(double y){double z=sqrt(1+y*(1.2+y));return y>=0?.4/(1+y+z):1-1.6/(1-y+z);}
inline double jp(double y){return .5*(1-(.6+y)/sqrt(1+y*(1.2+y)));}
inline double logf(v p){return f(p[0])+f(p[1])+f(p[2]);}
inline double fdet(v p){return exp(logf(p));}
inline v pp(v a){loop(i)a[i]=pp(a[i]);return a;}
struct eigen {
    m V;
    v d;
    eigen():V(eye()){}
    eigen(m a):V(eye()){
        for(int it=0;it<5;it++) {
            double q=0;
            loop(i)for(int j=i+1;j<3;j++){
                double h=a[i][j];q+=fabs(h);
                if(fabs(h)<1.e-16)continue;
                double b=.5*(a[j][j]-a[i][i]);
                double t=h/(b+copysign(sqrt(b*b+h*h),b));
                double c=1/sqrt(1+t*t),s=c*t;
                a[i][i]-=t*h;a[j][j]+=t*h;a[i][j]=a[j][i]=0;
                loop(k){
                    if(k!=i&&k!=j){
                        double x=a[k][i],y=a[k][j];
                        a[k][i]=a[i][k]=c*x-s*y;a[k][j]=a[j][k]=s*x+c*y;
                    }
                    double x=V[k][i],y=V[k][j];
                    V[k][i]=c*x-s*y;V[k][j]=s*x+c*y;
                }
            }
            if(q<1e-14)break;
        }
        d=d3(a);
    }
    m op(v p) const{return V*diag(p)*tran(V);}
    double neg()const{return min(d[0],0.)+min(d[1],0.)+min(d[2],0.);}
};
struct iv {
    double l,h;
    double mid()const{return .5*(l+h);}
    double rad()const{return .5*(h-l);}
    double mag()const{return max(abs(l),abs(h));}
};
inline iv ivc(double a,double e){return {a-e,a+e};}
inline iv operator+(iv a,iv b){return {a.l+b.l,a.h+b.h};}
inline iv operator+(iv a,double b){return {a.l+b,a.h+b};}
inline iv operator*(iv a,double b){return b>0?iv{a.l*b,a.h*b}:iv{a.h*b,a.l*b};}
inline iv operator*(iv a,iv b){return {min({a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l}),max({a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l})};}
struct box{v lo,hi;int depth;};
inline bool psd(m a){
  if(vmin(d3(a))<=0)return false;
  double q=a[0][0]*a[1][1]-a[0][1]*a[0][1];
  return q>0 && q*a[2][2]>a[0][0]*a[1][2]*a[1][2]+a[1][1]*a[0][2]*a[0][2]-2*a[0][1]*a[0][2]*a[1][2];
}
inline double det(m a){return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);}
inline m inverse(m a){
    m r;double d=det(a);
    loop(i)loop(j)r[i][j]=(a[(j+1)%3][(i+1)%3]*a[(j+2)%3][(i+2)%3]-a[(j+1)%3][(i+2)%3]*a[(j+2)%3][(i+1)%3])/d;
    return r;
}
inline double bit(double x){return x*x;}
constexpr double de=.08, rr=-152./875, sig=2./21;
inline double k0(double x){return rr*(expm1(sig*log1p(x))/sig-x);}
inline double k1(double x){return rr*expm1((sig-1)*log1p(x));}
inline double k2(double x){return rr*(sig-1)*pow(1+x,sig-2);}
inline double k3(double x){return rr*(sig-1)*(sig-2)*pow(1+x,sig-3);}
inline double ent(double x){return x-log1p(x);}
inline double sec(double x){if(abs(x)<1.e-5)return .5-x/3+x*x/4;return ent(x)/(x*x);}
inline double minQuad(double f,v g,m A,v h){
    // lower estimate for f + g' u + u' A u on |u|<=h by absorbing off-diagonals
    loop(i){
        double r=0;
        loop(j)if(i!=j)r+=abs(A[i][j])*h[j];
        double d=A[i][i]*h[i]-r, e=abs(g[i]);
        f-=h[i]*(2*d>e ? e*e/(4*d):e-d);
    }
    return f;
}

