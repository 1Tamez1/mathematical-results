#pragma once
#include "rank.hh"
namespace enclosure{
struct Count{
 long n=0,passed=0,empty=0;int depth=0;long phase[16]{},cap=100000;
};
struct Tree{
  const Fit& f;
  const Region& r;
  Tail t;
  const Relative a;
  Near near;Cap pc;Direct pn;Rank pr;double price;
  Count st;
  Tree(const Fit& base):f(base),r(f.r),t(r),a(f),near(f),pc(t),pn(f,t,f.good?lnprice(f):1),pr(f,t,f.good?lnprice(f):1){price=f.good?lnprice(f):1; double cst=exp(price)*1.000001;if(cst<1.8&&logdown(cst).lo()>price)t.cost=cst;}
  bool trim(v& l,v& h){
     if(!t.ok)return true;
     loop(k)h[k]=min(h[k],t.maxr[k+1]);
     b den=r.P/r.w[0];
     double low=(b(t.pmin)/r.w[0]).lo(),high=t.maxr[0];
     auto y=r.D[0];
     for(int it=0;it<2;it++){
        // d is a weighted mean of transverse r
        double mn=max(t.dmin,max(0x1p-17,ip(l,y).lo()));
        double mx=min(t.dmax,ip(h,y).hi());
        if(mn>mx)return false;
        high=min(high,(1+den*(1-b(mn))).hi());
        low=max(low,(1+den*(1-b(mx))).lo());
        for(int k=2;k>=0;k--){
            double b1=k==2?high:h[k+1],b2=k==2?low:l[k+1];
            if(r.ratio[k]>0)h[k]=min(h[k],(b(b1)/r.ratio[k]).hi());
            l[k]=max(l[k],(b(b2)*r.lc[k]).lo());
            if(h[k]<l[k])return false;
        }
        loop(k){
            if(k<2){
               if(r.lc[k]>0)h[k+1]=min(h[k+1],(b(h[k])/r.lc[k]).hi());
               l[k+1]=max(l[k+1],(b(l[k])*r.ratio[k]).lo());
            }
            if(r.w[k+1].lo()>0){
                b z=1-r.w[0]*max(low,(b(l[2])*r.ratio[2]).lo());
                loop(j)if(j!=k)z=z-r.w[j+1]*l[j];
                h[k]=min(h[k],(z/r.w[k+1]).hi());
            }
            if(h[k]<l[k])return false;
        }
     }
     return true;
  }
};
}
