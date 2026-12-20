#include "tree.hh"
#include <cfenv>
#include <ctime>
using namespace enclosure;
inline v splits(const Leaf& q){
    v l=q.low(),h=q.high();
    return v{q.id<0?0:q.rad[0]*(2.2+q.pt[0]*2.4), (sqrt(h[1])-sqrt(l[1]))*.85, (sqrt(h[2])-sqrt(l[2]))*.85};
}
inline int pick(v x){int a=0;loop(i)if(x[i]>x[a])a=i;return a;}
struct Task {
   v l{},h{1024,1024,1024};
   int depth=0;
};
struct Work{
   long refs=0,out=0,steps=0,tests=0,passed=0,cap=1000000,maxList=0;
   long counts[24]{},levels[52]{},phases[16]{};
   int dbg=0,maxdepth=0,level=0;
   double coarsen=1;
   double begin=clock();
   double elapsed()const{return (clock()-begin)/CLOCKS_PER_SEC;}
   long refstep=0;
   void print(const Leaf& q, int p=0){
      printf("panel %d state %d refs %ld out %ld count %ld tests %ld passed %ld maxList %ld max depths %d,%d time %.2f\n",q.id,p,refs,out,steps,tests,passed,maxList,level,maxdepth,elapsed());
      printf("causes");for(int k=0;k<16;k++)printf(" %ld",phases[k]);printf("\n");
      if(dbg){
        for(int k=0;k<52;k++)if(levels[k])printf("%d:%ld ",k,levels[k]);
        printf("\n");
      }
      fflush(stdout);
   }
};
struct Stage{
    const Leaf& q;
    Work& s;
    Region r;
    Fit f;
    Tree t;
    vector<Task> pend;
    Stage(const Leaf& a,Work& b):q(a),s(b),r(q),f(r),t(f){}
    int test(Task w){
        v& l=w.l;v& h=w.h;
        if(!t.trim(l,h)){s.out++;return 1;}
        if(++s.steps>s.cap)return -1;
        s.maxdepth=max(s.maxdepth,w.depth);
        v u,e,vq;
        loop(i){
            b x=b::two(l[i],h[i])-1;
            u[i]=x.x;e[i]=x.e;vq[i]=x.mag();
        }
        auto done=[&](int k){s.phases[k]++;s.passed++;return 1;};
        auto defer=[&](int k){s.counts[k]++;pend.push_back(w);return 1;};
        double height=vmax(vq);
        if(height<=.015625)return done(12);
        if((vmax(h)>10 || ip(l,r.D[0]).lo()<.075)&&t.t.ok&&t.t.price(l,h))return done(11);
        if((vmax(h)>3||ip(l,r.D[0]).lo()<.5)&&t.pc.check(l,h))return done(13);
        if(vmax(h)>1.75&&t.pr.check(l,h))return done(15);
        if(vmax(h)>2.7&&t.pn.check(l,h))return done(14);
        if(height<.40 && t.near.check(vq))return done(9);
        if(height<.25&&f.radS>.08)return defer(0);
        double dir=max(.01,norm(vq));
        double err=norm(e)/dir;
        double scale=f.radS*s.coarsen*(height>1.5?min(7.,sqrt(height)*1.3):1);
        if(q.lev<36 && height>3.){
          // preempt subdivision when one reference direction is nearly forced
          double z=f.radS-0.00679;
          if(vmax(l)>8 && z*sqrt(vmax(l))>.19 && err<.43)return defer(5);
          if(dir>9 && z>.032 && err<.12)return defer(5);
        }
        if(f.radS>.016&&err<.3*scale)return defer(1);
        Shape p(t.a,u,e);
        Mover mover(p);
        s.tests++;s.levels[q.lev]++;
        if(height>1.4&&p.ok&&product(p,t.price))return done(10);
        if(mover.check(0))return done(mover.why);
        s.phases[mover.why]++;
        if(w.depth>=80||vmax(e)<2e-6){
            if(q.lev<36)return defer(2);
            printf("FAIL ref %d pos (%g,%g,%g) lev %d step %d at u(%g,%g,%g) h(%g,%g,%g) depth %d\n",q.id,q.pt[0],q.pt[1],q.pt[2],q.lev,mover.why,u[0],u[1],u[2],e[0],e[1],e[2],w.depth);
            mover.check(1);puts("");fflush(stdout);
            return 0;
        }
        double wgt=.45+min(.9,1.5/dir);
        double threshold=(mover.why==5?4.5:2.0)*scale*wgt;
        if(q.lev<35 && f.radS>.012&& err<threshold)return defer(3);
        if(q.lev<35&&height<.22 && f.radS>.047 && mover.why==5)return defer(4);
        int k=0;
        v d=e;
        double drad=max(.00001,1+dot(r.D[0].mid(),u));
        loop(i)d[i]*=sqrt(.08+r.w[i+1].x)/sqrt(.6+abs(u[i]))+1.6*r.D[0][i].x/drad;
        loop(i)if(d[i]>d[k])k=i;
        double z=(l[k]+h[k])*.5;
        if(h[k]+2>3*(l[k]+2))z=sqrt((l[k]+.5)*(h[k]+.5))-.5;
        assert(z>l[k]&&z<h[k]);w.depth++;
        Task left=w;left.h[k]=z;
        int j=test(left);if(j!=1)return j;
        l[k]=z;
        return test(w);
    }
    int visit(const vector<Task>& in){
       if(!t.t.ok || !t.a.good || f.radS>.16 || !t.near.good){
          pend=in;return 1;
       }
       f.center_fields(q);
       for(auto& d:in){
          int j=test(d);if(j!=1)return j;
       }
       return 1;
    }
};
int row(const Leaf& q,const vector<Task>& in,Work& s){
    if(q.outside()){s.out++;return 1;}
    s.refs++;s.level=max(s.level,q.lev);
    if(s.refs>5000000)return -1;
    if(s.dbg>=2&&q.lev<=8){printf("progress lev%d path %llu ref %ld steps %ld t%.3g\n",q.lev,q.path,s.refs,s.steps,s.elapsed());fflush(stdout);}
    if(q.lev<34&&q.id>=11){
       v lo=q.low(),hi=q.high();
       if(q.pt[0]*(1+(1-hi[1])*(1-hi[2]))>1.00001){
          Leaf L,R;q.split(0,L,R);if(R.outside())return row(L,in,s);
       }
       if(q.pt[1]>(1-q.pt[1])*hi[2]+.00001){
          Leaf L,R;q.split(1,L,R);if(R.outside())return row(L,in,s);
       }
    }
    auto step0=s.steps;
    vector<Task> rem;
    {
       Stage a(q,s);
       int j=a.visit(in);if(j!=1)return j;
       rem.swap(a.pend);
    }
    s.maxList=max(s.maxList,long(rem.size()));
    if(s.dbg>=3&&s.refs<60)printf("lev %d %.5g %.5g %.5g got %zu left %zu work %ld\n",q.lev,q.pt[0],q.pt[1],q.pt[2],in.size(),rem.size(),s.steps-step0);
    if(rem.empty())return 1;
    if(q.lev>=42)return 0;
    Leaf L,R;int i=pick(splits(q));q.split(i,L,R);
    int j=row(L,rem,s);if(j!=1)return j;
    return row(R,rem,s);
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559);
    static_assert((-3LL>>1)==-2);
    static_assert(sizeof(long)>=8&&sizeof(int)==4);
    assert(fegetround()==FE_TONEAREST);
    assert(argc>=3);
    int panel=atoi(argv[1]),block=atoi(argv[2]);
    assert(panel>=7&&panel<=15);
    int n=(panel>=9&&panel<=11)?4:0;
    assert(0<=block&&block<(1<<n));
    Leaf q;q.read("fields",panel);
    for(int k=n-1;k>=0;k--){
        Leaf l,r;int j=pick(splits(q));q.split(j,l,r);
        q=(block>>k)&1?std::move(r):std::move(l);
    }
    printf("block %d %d\n",panel,block);
    Work s;s.cap=argc>3?atol(argv[3]):200000000;
    s.coarsen=argc>4?atof(argv[4]):1;
    s.dbg=argc>5?atoi(argv[5]):1;
    int ret=row(q,vector<Task>{Task{}},s);
    s.print(q,ret);
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    if(ret!=1)return 2;
    return 0;
}
