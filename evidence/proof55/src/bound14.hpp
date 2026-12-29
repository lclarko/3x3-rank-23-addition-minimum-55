// Reduced to the rank test and inner-action construction used by early.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <map>
#include <cstdlib>
#include <vector>
#include <ctime>
#include <string>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=unsigned;
using B=uint64_t;
using W=uint16_t;
using Matrix=array<W,9>;
constexpr U bit(int i){return 1u<<i;}
constexpr U low(U x){return x&-x;}
constexpr U ix(U x){return countr_zero(x);}
constexpr U dot(U a,U b){return popcount(a&b)%2;}
constexpr U outer(U x,U y){return ((x&1)?y:0)^((x&2)?y<<3:0)^((x&4)?y<<6:0);}
U applyRow(U x,U m){return ((x&1)?m&7:0)^((x&2)?m>>3&7:0)^((x&4)?m>>6:0);}
U mul(U a,U b){return applyRow(a&7,b)+8*applyRow(a>>3&7,b)+64*applyRow(a>>6,b);}
U transpose3(U x){U y=0;for(;x;x&=x-1)y|=bit((ix(x)%3)*3+ix(x)/3);return y;}
struct Set{
    B a[8]{};
    void add(U x){a[x>>6]|=B(1)<<(x&63);}
    void meet(const Set& b){for(int j=0;j<8;j++)a[j]&=b.a[j];}
    bool any()const{B t=0;for(auto v:a)t|=v;return t;}
    U size()const{U n=0;for(auto v:a)n+=popcount(v);return n;}
};
static Set nonzero,odd[512],even[512],anchor[512];
struct Inner{W a[512],b[512];};
static vector<Inner> actions;
static void init(){
    for(U w=1;w<512;w++){
        nonzero.add(w);
        for(U z=0;z<512;z++)(dot(w,z)?odd[z]:even[z]).add(w);
        for(U t=1;t<512;t++)if(mul(w,t)==273){
            Inner g{};assert(mul(t,w)==273);
            for(U x=0;x<512;x++){g.a[x]=mul(x,w);g.b[x]=mul(t,x);}
            actions.push_back(g);break;
        }
    }
    assert(actions.size()==168);
    U n=0;
    for(U u=1;u<512;u++)for(U v=1;v<512;v++){
        bool keep=true;
        for(auto& g:actions)if(g.a[u]>u||(g.a[u]==u&&g.b[v]>v)){keep=false;break;}
        if(keep){anchor[u].add(v);n++;}
    }
    assert(n==2079);
}
struct Span{
    U v[9]{};
    bool enter(U x){
        while(x&&v[ix(x)])x^=v[ix(x)];
        if(!x)return false;
        v[ix(x)]=x;return true;
    }
    bool has(U x)const{
        while(x&&v[ix(x)])x^=v[ix(x)];
        return !x;
    }
};
struct Bound{
    U basis[9],field[9];
    Set row;
    bool tight;
    // -1 impossible, 0 no condition on an individual dyad, 1 stored.
    int make(const Matrix& a,int n){
        if(n>=11)return 0;
        if(!n){for(auto x:a)if(x)return -1;return 0;}
        fill_n(basis,9,0);
        U nulls[9];int d=0,rank=0;
        for(int j=0;j<9;j++){
            U x=a[j],tag=bit(j);
            while(x&&basis[ix(x)]){
                int i=ix(x);x^=basis[i];tag^=field[i];
            }
            if(x){
                if(++rank>n)return -1;
                basis[ix(x)]=x;field[ix(x)]=tag;
            }else{
                nulls[d++]=tag;
                if(d>10-n)return 0; // even maximum final rank leaves two free hits
            }
        }
        tight=rank==n;
        row=nonzero;for(int j=0;j<d;j++)row.meet(even[nulls[j]]);
        return 1;
    }
    Set column()const{
        // Linear equations for the left annihilator by back-substitution.
        Set out=nonzero;
        for(int j=0;j<9;j++)if(!basis[j]){
            U h=bit(j);
            for(int i=j-1;i>=0;i--)if(dot(h,basis[i]))h|=bit(i);
            out.meet(even[h]);
        }
        return out;
    }
    U preimage(U u)const{
        U z=0;
        while(u){
            int j=ix(u);if(!basis[j])return 0;
            z^=field[j];u^=basis[j];
        }
        return z;
    }
    void restrict(U u,Set& q)const{
        U x=preimage(u);
        if(tight){assert(x);q.meet(odd[x]);}else if(!x)q.meet(row);
    }
};
int rank3(U z){Span p;int r=0;for(int i=0;i<3;i++)r+=p.enter((z>>(3*i))&7);return r;}
