#include "tailfix.hh"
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
    Region r(q);Tail t(r);
    if(t.tails(tol)){st.f++;return 1;}
    st.h[t.phase]++;
    if(q.lev>=48){
      printf("FAIL %d at %.10g %.10g %.10g rad %.8g %.8g %.8g\n",t.phase,q.pt[0],q.pt[1],q.pt[2],q.rad[0],q.rad[1],q.rad[2]);
      if(t.ok)t.tails(tol,0x1p-17,1);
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
    const char* root=argc>1?argv[1]:"fields";
    int ret=1;
    for(int i=argc>3?atoi(argv[3]):-1;i<(argc>4?atoi(argv[4]):16);i++){
        Leaf q;q.read(root,max(i,0));q.id=i;
        if(i<0){q.pt[0]=0x1p-25;q.rad[0]=0x1p-25;}
        Stat s;s.cap=250000;
        int j=rec(q,s,argc>2?atof(argv[2]):1024);
        printf("%2d %2d %ld %ld %ld %ld",i,j,s.n,s.f,s.out,s.depth);
        for(int k=0;k<9;k++)printf(" %ld",s.h[k]);
        puts("");fflush(stdout);
        if(j!=1)ret=0;
    }
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    return !ret;
}

