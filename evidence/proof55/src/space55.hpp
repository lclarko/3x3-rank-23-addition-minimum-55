// GF(2), row-major 3 by 3, W is the direct output label. Highest pivot first.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#if defined(NDEBUG)
#error "Assertions are required"
#endif
using namespace std;
namespace m55a {
using U=unsigned;
using L=uint64_t;
using W=uint16_t;
using Vec=vector<U>;
inline U bit(U i){assert(i<32);return 1u<<i;}
inline L flag(U i){assert(i<64);return L(1)<<i;}
template<class T> inline U first(T x){assert(x);return countr_zero(x);}
inline int hi(U x){assert(x);return bit_width(x)-1;}
inline U parity(U x,U y){return popcount(x&y)&1;}
inline U tr(U x){
    U t=0;
    while(x){U i=first(x); t|=bit(3*(i%3)+i/3); x&=x-1;}
    return t;
}
inline U vm(U x,U y){
    return ((x&1)?y&7:0)^((x&2)?(y>>3)&7:0)^((x&4)?(y>>6)&7:0);
}
inline U mul(U x,U y){
    return vm(x,y)|(vm(x>>3,y)<<3)|(vm(x>>6,y)<<6);
}
inline Vec gl;
inline U inv[512];
inline void general(){
    assert(gl.empty());
    for(U x=1;x<512;x++)for(U y=1;y<512;y++)if(mul(x,y)==273){
        assert(mul(y,x)==273&&!inv[x]);gl.push_back(x);inv[x]=y;
    }
    assert(gl.size()==168);
}
struct Basis{
    array<W,9> b{};
    U piv=0;
    U rem(U x)const{
        for(U j=x&piv;j;j=x&piv)x^=b[hi(j)];
        return x;
    }
    bool add(U x){
        assert(x<512);
        x=rem(x);if(!x)return false;
        int i=hi(x);
        for(U z=piv;z;z&=z-1)if(b[first(z)]&bit(i))b[first(z)]^=x;
        b[i]=x;piv|=bit(i);return true;
    }
    int rank()const{return popcount(piv);}
    Vec terms()const{
        Vec t;
        for(U z=piv;z;z&=z-1)t.push_back(b[first(z)]);
        return t;
    }
    // Unique compact key. Complement entries need d*(9-d) <= 20 bits.
    U key()const{
        U x=0;
        for(U z=piv;z;z&=z-1){
            U y=b[first(z)];
            for(U t=511^piv;t;t&=t-1)x=2*x+bool(y&(t&-t));
        }
        return (piv<<20)|x;
    }
    U encode(U x)const{
        x=rem(x);U z=0;
        int i=0;
        for(U m=511^piv;m;m&=m-1,i++)if(x&(m&-m))z|=bit(i);
        return z;
    }
    U lift(U z)const{
        U x=0;
        for(U m=511^piv;m;m&=m-1,z>>=1)if(z&1)x|=m&-m;
        assert(!z);return x;
    }
};
inline Basis basis(const Vec& v){Basis b;for(auto x:v)b.add(x);return b;}
inline Vec span(const Vec& v){
    Vec a{0};for(auto x:v){int k=a.size();for(int i=0;i<k;i++)a.push_back(x^a[i]);}
    return a;
}
inline int rank3(U x){return basis({x&7,(x>>3)&7,x>>6}).rank();}
struct Bound{
    int cap=-1,lb=-1;
    Vec v;
};
inline Bound orig[496];
inline void readrows(string path){
    ifstream in(path);assert(in);
    string line;
    for(int k=0;k<496;k++){
        assert(getline(in,line));
        istringstream s(line);
        int i,n;auto& a=orig[k];
        assert(s>>i>>a.cap>>n&&i==k&&0<=n&&n<=9);
        for(int j=0;j<n;j++){U x;assert(s>>x&&x&&x<512);a.v.push_back(x);}
        assert(basis(a.v).rank()==n&&s>>a.lb);
        string rest;assert(!(s>>rest)&&a.cap>=0&&a.lb>=0&&a.cap+a.lb<=23);
    }
    assert(!getline(in,line)&&in.eof());
}
inline int cap(int id){
    assert(0<=id&&id<496);
    switch(id){
        case 90:case 94:return 10;

        case 410:return 6;
        case 478:return 4;
        default:return orig[id].cap;
    }
}
inline constexpr int hlist[]={410,411,413,414,416,427,428,432};
struct Act{
    U l,r,t;
    U w(U z)const{return mul(mul(l,t?tr(z):z),r);}
    pair<U,U> uv(U a,U b)const{
        if(t){U c=tr(a);a=tr(b);b=c;}
        return {mul(tr(inv[l]),a),mul(b,tr(inv[r]))};
    }
};
inline vector<Act> stabilizer(Basis H){
    vector<Act> G;
    auto v=H.terms();
    for(U l:gl)for(U r:gl)for(U t:{0u,1u}){
        Act g{l,r,t};
        if(all_of(v.begin(),v.end(),[&](U x){return !H.rem(g.w(x));}))G.push_back(g);
    }
    assert(!G.empty()&&56448%G.size()==0);
    return G;
}
inline long long gauss(int n,int k){
    long long m=1,d=1;
    for(int i=0;i<k;i++){m*=((1LL<<(n-i))-1);d*=((1LL<<(k-i))-1);}
    assert(!(m%d));return m/d;
}
inline bool in(L s,U x){return (s>>x)&1;}
inline L with(L m,U x){L s=m;for(;m;m&=m-1)s|=flag(first(m)^x);return s;}
inline vector<L> lattice6(){
    vector<L> all{1};set<L> known{1};
    for(size_t i=0;i<all.size();++i){
        L s=all[i];
        for(L x=~s;x;){
            L next=with(s,first(x));x&=~next;
            if(known.insert(next).second)all.push_back(next);
        }
    }
    assert(all.size()==2825);return all;
}
} // namespace m55a
