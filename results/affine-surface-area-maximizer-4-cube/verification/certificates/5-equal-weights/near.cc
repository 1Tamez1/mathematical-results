#include "near.hh"
#include <cfenv>
using namespace enclosure;
inline v splits(const Leaf& q){
    v l=q.low(),h=q.high();
    return v{q.id<0?0:q.rad[0]*(2.2+q.pt[0]*2.4), (sqrt(h[1])-sqrt(l[1]))*.85, (sqrt(h[2])-sqrt(l[2]))*.85};
}
inline int pick(v x){int a=0;loop(i)if(x[i]>x[a])a=i;return a;}
struct Stat{long n=0,f=0,out=0,depth=0,cap=0;long h[12]{};};
int rec(const Leaf& q,Stat& st,double tol){
    if(q.outside()){st.out++;return 1;}
    if(++st.n>st.cap)return -1;
    st.depth=max(st.depth,long(q.lev));
    Region r(q);Fit f(r);Near t(f);
    v h{tol,tol,tol};
    if(t.check(h)){st.f++;return 1;}
    st.h[t.failed]++;
    if(q.lev>=45){
      printf("FAIL %d at %.10g %.10g %.10g rad %.8g %.8g %.8g\n",t.failed,q.pt[0],q.pt[1],q.pt[2],q.rad[0],q.rad[1],q.rad[2]);
      if(t.good){
          printf("S err %g Pi err %g denom %g\n",f.radS,f.radPi,1+inn(f.C0.mid(),r.S.mid()));
          t.check(h,2);t.check(.5*h,2);t.check(v{},2);
      }
      return 0;
    }
    Leaf a,b0;int k=pick(splits(q));q.split(k,a,b0);
    int j=rec(a,st,tol);if(j!=1)return j;
    return rec(b0,st,tol);
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559);
    static_assert((-3LL>>1)==-2);
    assert(fegetround()==FE_TONEAREST);
    int ret=1;
    for(int i=argc>2?atoi(argv[2]):-1;i<(argc>3?atoi(argv[3]):16);i++){
        Leaf q;q.read("fields",max(i,0));q.id=i;
        if(i<0){q.pt[0]=0x1p-25;q.rad[0]=0x1p-25;}
        Stat s;s.cap=argc>4?atol(argv[4]):30000;
        int j=rec(q,s,argc>1?atof(argv[1]):.01);
        printf("%2d %2d %ld %ld %ld %ld",i,j,s.n,s.f,s.out,s.depth);
        for(int k=0;k<4;k++)printf(" %ld",s.h[k]);
        puts("");fflush(stdout);
        if(j!=1)ret=0;
    }
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    return !ret;
}
