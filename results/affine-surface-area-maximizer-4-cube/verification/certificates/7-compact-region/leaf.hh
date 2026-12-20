#pragma once
#include "alg.hh"
#include <string>
#include <cstring>
struct Tab {
    int D[3]{};
    int64_t e=0;
    vector<int64_t> t;
    int64_t low=0,high=0;
    static constexpr double unit=2147483648.;
    void calc(){
        assert(!t.empty());
        auto r=minmax_element(t.begin(),t.end());
        low=*r.first-e;high=*r.second+e;
        assert(low>-(1LL<<42)&&high<(1LL<<42));
    }
    void read(FILE* f){
        assert(fread(D,4,3,f)==3);
        assert(fread(&e,8,1,f)==1 && e>=0);
        loop(i)assert(D[i]>0&&D[i]<=19);
        t.resize(D[0]*D[1]*D[2]);assert(fread(t.data(),8,t.size(),f)==t.size());calc();
    }
    void split(int dim,Tab &L,Tab &R)const{
        int d=D[dim],n=d-1;
        if(!n){L=*this;R=*this;return;}
        loop(i)L.D[i]=R.D[i]=D[i];
        L.e=R.e=e+n;
        L.t.resize(t.size());R.t.resize(t.size());
        int step=1;for(int i=dim+1;i<3;i++)step*=D[i];
        int64_t a[20];
        for(int p=0;p<int(t.size());p+=d*step){
            for(int j=p;j<p+step;j++){
                for(int i=0;i<d;i++)a[i]=t[j+i*step];
                for(int k=0;k<d;k++){
                    L.t[j+k*step]=a[0];R.t[j+(n-k)*step]=a[n-k];
                    for(int i=0;i<n-k;i++)a[i]=(a[i]+a[i+1])>>1;
                }
            }
        }
        L.calc();R.calc();
    }
};
struct Leaf {
    int id,lev=0;
    v pt,rad;
    array<Tab,84> fields;
    void read(const char* root,int n){
        char file[1024];snprintf(file,sizeof(file),"%s/panel_%02d.bin",root,n);
        FILE* f=fopen(file,"rb");assert(f);
        assert(fread(&id,4,1,f)==1&&id==n);
        for(int i=0;i<3;i++){
            assert(fread(&pt[i],8,1,f)==1&&fread(&rad[i],8,1,f)==1);
            assert(abs(pt[i])<1. && rad[i]>0 && rad[i]<.5);
        }
        for(auto& q:fields)q.read(f);
        assert(getc(f)==EOF);fclose(f);
    }
    unsigned long long path=1;
    void split(int dim,Leaf& L,Leaf& R)const{
        L.id=R.id=id;L.lev=R.lev=lev+1;
        L.rad=R.rad=rad;L.rad[dim]=R.rad[dim]=rad[dim]*.5;
        L.pt=R.pt=pt;L.pt[dim]-=L.rad[dim];R.pt[dim]+=R.rad[dim];
        L.path=path*2;R.path=path*2+1;
        for(int i=0;i<84;i++)fields[i].split(dim,L.fields[i],R.fields[i]);
    }
    iv bound(int i)const{auto& a=fields[i];return iv{a.low/Tab::unit,a.high/Tab::unit};}
    double err()const{return (lev+3)*0x1p-49;}
    v low()const{double e=err();v u=pt-rad;loop(i)u[i]=max(0.,u[i]-e);return u;}
    v high()const{double e=err();v u=pt+rad;loop(i)u[i]+=e;return u;}
    bool outside()const{
        v l=low(),h=high();
        return l[1]>(1-l[1])*h[2]+1e-14 || l[0]*(1+(1-h[1])*(1-h[2]))>1.00000000000001;
    }
};



