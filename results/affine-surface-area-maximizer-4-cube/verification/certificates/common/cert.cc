// Sparse 3-var Chebyshev products. 256 fractional bits, signed 320-bit ring.
#include <cstdint>
#include <vector>
#include <cstring>
#include <cassert>
#include <algorithm>
using std::size_t;
using U=uint64_t;
using U2=__uint128_t;
struct Val {U v[5];};
struct Row {uint32_t key, order; Val m;};
static_assert(sizeof(Row)==48);
static constexpr uint32_t MASK=1023;
static_assert(sizeof(U2)==16);
static inline Val prod(const Val &a,const Val &b,int negative){
    // magnitude divided by 2^259 rounded down
    U t[10]={};
    for (int i=0;i<5;i++){
        U c=0;
        for(int j=0;j<5;j++){
            U2 z=U2(a.v[i])*b.v[j]+t[i+j]+c;
            t[i+j]=U(z);
            c=z>>64;
        }
        t[i+5]=c;
    }
    assert(!(t[9]>>2));
    Val z;
    for(int i=0;i<5;i++)z.v[i]=(t[i+4]>>3)|(t[i+5]<<61);
    if(negative){
        U c=1;
        for(int i=0;i<5;i++){U2 w=U2(~z.v[i])+c; z.v[i]=U(w); c=w>>64;}
    }
    return z;
}
static inline void add(Val &a,const Val& b){
    U c=0;
    for(int i=0;i<5;i++){U2 u=U2(a.v[i])+b.v[i]+c; a.v[i]=U(u); c=u>>64;}
}
static inline int coord(uint32_t key,int i){return (key>>(10*i))&MASK;}
static std::vector<Val> grid;
static std::vector<unsigned char> used;
static std::vector<Row> points;
static std::vector<uint32_t> indices;
extern "C" const Row* calc(int na,const void*u1,int nb,const void*u2,int limit,int l,int m,int n,size_t*out){
    std::vector<Row> va(na),vb(nb);
    std::memcpy(va.data(),u1,48*size_t(na));
    std::memcpy(vb.data(),u2,48*size_t(nb));
    auto a=va.data(),b=vb.data();
    assert(l<=1024&&m<=1024&&n<=1024);
    size_t sz=size_t(l)*m*n;
    assert(sz<=25000000);
    if(sz>grid.size()){grid.resize(sz);used.resize(sz);}
    points.clear();indices.clear();
    for(int i=0;i<na;i++){
        auto &u=a[i];
        int x=coord(u.key,2),y=coord(u.key,1),z=coord(u.key,0);
        for(int j=0;j<nb;j++){
            auto &v=b[j];
            if(int(u.order+v.order)<=limit)break;
            int x1=coord(v.key,2),y1=coord(v.key,1),z1=coord(v.key,0);
            int xa[2]={x+x1,std::abs(x-x1)},ya[2]={y+y1,std::abs(y-y1)},za[2]={z+z1,std::abs(z-z1)};
            assert(xa[0]<l && ya[0]<m && za[0]<n);
            Val h=prod(u.m,v.m,(u.key^v.key)>>31);
            for(auto xx:xa)for(auto yy:ya)for(auto zz:za){
                uint32_t index=(xx*m+yy)*n+zz;
                if(!used[index]){
                    used[index]=1;indices.push_back(index);
                    points.push_back({uint32_t((xx<<20)+(yy<<10)+zz),0,{}});
                }
                add(grid[index],h);
            }
        }
    }
    *out=points.size();
    for(size_t i=0;i<points.size();i++){
        auto k=indices[i]; points[i].m=grid[k];
        grid[k]={}; used[k]=0;
    }
    return points.data();
}

// absolute product truncated to units of 2^-256
inline Val multp(const Val&a,const Val&b){
    U t[10]={};
    for(int i=0;i<5;i++){
        U c=0;
        for(int j=0;j<5;j++){
            U2 z=U2(a.v[i])*b.v[j]+t[i+j]+c;
            t[i+j]=U(z);
            c=z>>64;
        }
        t[i+5]=c;
    }
    assert(t[9]==0);
    Val w;
    for(int i=0;i<5;i++)w.v[i]=t[i+4];
    return w;
}
inline void update(Val&a,const Val&b,bool minus){
    if(minus){
        U c=1;
        for(int i=0;i<5;i++){U2 w=U2(~b.v[i])+a.v[i]+c; a.v[i]=U(w); c=w>>64;}
    } else add(a,b);
}
inline bool ntiny(const Val&a){return a.v[0]>=256||(a.v[1]|a.v[2]|a.v[3]|a.v[4]);}
using std::vector;
static vector<Val> data;
static vector<int> positions;
static vector<uint32_t> keys;
static vector<Row> export_rows;
extern "C" const Row* lift(const void*bytes,size_t size,int nx,int ny,int nz,int nf,int n,size_t*out,U*counts){
    assert(size%48==0 && size);
    vector<Row> source(size/48);
    std::memcpy(source.data(),bytes,size);
    const Row*in=source.data();
    assert(nx<=1024&&ny<=1024&&nz<=1024&&nf<=24);
    size_t sz=size_t(nx)*ny*nz;
    assert(sz<=53000000);
    positions.assign(sz,-1); keys.clear(); data.clear();
    export_rows.clear();
    auto cur=in;
    U work=0;
    for(int m=0;m<n;m++){
        auto count=cur->key;
        auto a=++cur; cur+=count;
        if(!count)continue;
        auto b=cur; cur+=b->order;
        auto c=cur; cur+=c->order;
        auto d=cur; cur+=d->order;
        for(auto i=a;i<b;i++){
            int ix=i->key&MASK;
            for(auto j=b;j<c;j++){
                int iy=j->key&MASK;
                Val xy=multp(i->m,j->m);
                if(!ntiny(xy))continue;
                for(auto k=c;k<d;k++){
                    int iz=k->key&MASK;
                    Val xyz=multp(xy,k->m);
                    if(!ntiny(xyz))continue;
                    assert(ix<nx&&iy<ny&&iz<nz);
                    if(!ntiny(multp(xyz,d->m)))continue;
                    auto &p=positions[(ix*ny+iy)*nz+iz];
                    if(p<0){
                        p=int(keys.size()); keys.push_back((ix<<20)+(iy<<10)+iz);
                        assert(keys.size()*nf<=15000000);
                        data.resize(keys.size()*nf);
                    }
                    auto dst=&data[p*nf];
                    uint32_t sg=i->key^j->key^k->key;
                    for(auto h=d;h<cur;h++){
                        auto l=h->key&MASK;
                        assert(int(l)<nf);
                        Val v=multp(xyz,h->m);
                        update(dst[l],v,(sg^h->key)>>31);
                        work++;
                    }
                }
            }
        }
    }
    for(size_t p=0;p<keys.size();p++)for(int l=0;l<nf;l++){
        Val h=data[p*nf+l];
        if(!(h.v[1]|h.v[2]|h.v[3]|h.v[4])&&(h.v[0]>>31)==0)continue;
        if((h.v[1]&h.v[2]&h.v[3]&h.v[4])==~U(0)&&((~h.v[0])>>31)==0)continue;
        export_rows.push_back({keys[p],uint32_t(l),h});
    }
    assert(cur==in+source.size());
    *out=export_rows.size(); *counts=work;
    return export_rows.data();
}
