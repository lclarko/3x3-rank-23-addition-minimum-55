// A second coordinate implementation for checking the domains before the rank search.
// Use the least full nine-bit representative of each coset, without the solver headers.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#ifdef NDEBUG
#error Keep assertions
#endif
namespace checkgeom {
using namespace std;
using U=unsigned;
using L=uint64_t;
using P=uint16_t;
using Q=uint8_t;
using Label=array<P,9>;
using Pair=array<L,2>;
using Perm=array<Q,128>;
template<int size>using Bundle=array<Q,size>;
inline U bit(int n){return 1u<<n;}
inline L flag(int n){return L(1)<<(n%64);}
inline U dot(U x,U y){return popcount(x&y)&1;}
inline U group(U x){return countr_zero(x);}
inline U remove(U x){return x&(x-1);}
inline bool has(const Pair& p,U x){return (p[x/64]&flag(x))!=0;}
inline void add(Pair& p,U x){p[x/64]|=flag(x);}
inline U plane(U a,U b){
    U z=0;for(int j=0;j<3;j++)if(a&bit(j))z|=b<<(3*j);
    return z;
}
inline P act(const Label& m,U x){
    U r=0;while(x){r^=m[group(x)];x=remove(x);}
    return P(r);
}
inline vector<U> extend(const vector<U>& v){
    vector<U> z{0};
    for(auto a:v)for(size_t i=0,n=z.size();i<n;i++)z.push_back(z[i]^a);
    sort(z.begin(),z.end());assert(adjacent_find(z.begin(),z.end())==z.end());
    return z;
}
struct Low{
    Label a{};
    U piv=0;
    void put(U x){
        for(U z=x&piv;z;z=x&piv)x^=a[group(z)];
        if(!x)return;
        int i=group(x);
        for(U z=piv;z;z=remove(z))if(a[group(z)]&bit(i))a[group(z)]^=x;
        a[i]=P(x);piv|=bit(i);
    }
    explicit Low(const vector<U>& generators){for(U v:generators)put(v);}
    Low()=default;
};
struct Key{
    size_t operator()(const Label& k)const noexcept{
        L h=0;for(U x:k)h=521*h+x;
        return size_t(h);
    }
};
struct Atlas{
    vector<U> table[496];
    int bound[496]{},capacity[496]{};
    vector<Label> matrices;
    explicit Atlas(string dir){
        ifstream f(dir+"/original.tsv");assert(f);
        for(int k=0;k<496;k++){
            int id;U n;
            assert(f>>id>>capacity[k]>>n&&id==k&&n<=9);
            for(U j=0;j<n;j++){
                U x;assert(f>>x&&x&&x<512);table[k].push_back(x);
            }
            assert(f>>bound[k]&&bound[k]+capacity[k]<=23);
            assert(U(popcount(Low(table[k]).piv))==n);
        }
        f>>ws;assert(f.eof());
        assert(capacity[90]==11&&capacity[94]==11&&capacity[410]==7&&capacity[478]==5);
        capacity[90]=capacity[94]=10;capacity[410]=6;capacity[478]=4;
        using Three=array<U,3>;
        vector<Three> gl;
        for(U i=1;i<8;i++)for(U j=1;j<8;j++)for(U k=1;k<8;k++)
            if(i!=j&&i!=k&&j!=k&&(i^j^k))gl.push_back({i,j,k});
        assert(gl.size()==168);
        for(auto r:gl)for(auto c:gl)for(bool t:{false,true}){
            Label a{};
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)a[3*i+j]=P(t?plane(r[j],c[i]):plane(r[i],c[j]));
            matrices.push_back(a);
        }
        assert(set<Label>(matrices.begin(),matrices.end()).size()==56448);
    }
};
// Direct minimum extraction for the small collision lists. This keeps the
// active length explicit even when three copies of the marked letter are fixed.
template<size_t n> inline void smallOrder(array<Q,n>& v,int length=int(n)){
    assert(0<=length&&size_t(length)<=n);
    for(int j=0;j<length;j++){
        int pick=j;
        for(int k=j+1;k<length;k++)if(v[k]<v[pick])pick=k;
        swap(v[j],v[pick]);
    }
}
struct Space{
    const Atlas& tab;
    int id,d;
    U full[128]{},base[512]{},masks[128]{};
    vector<Perm> groupMaps;
    map<Pair,int> supra;
    vector<pair<Pair,int>> cuts;
    explicit Space(const Atlas& t,int k,string dir):tab(t),id(k){
        auto s=extend(t.table[k]);
        d=512/int(s.size());assert(d==64||d==128);
        U n=0;
        for(U x=0;x<512;x++){
            U m=x;
            for(U v:s)m=min(m,x^v);
            if(m==x)full[n++]=x;
            base[x]=base[m];if(m==x)base[x]=n-1;
        }
        assert(n==U(d));
        for(U w=0;w<n;w++)for(U z=0;z<n;z++)assert((full[w]^full[z])==full[w^z]);
        for(U u=1;u<512;u++){
            if(any_of(s.begin(),s.end(),[&](U v){return dot(u,v);}))continue;
            U a=0;for(U j=1;j<n;j*=2)if(dot(u,full[j]))a|=j;
            assert(a&&!masks[a]);masks[a]=u;
        }
        set<Perm> perms;
        for(auto& a:t.matrices)if(fixes(a,t.table[k])){
            Perm p{};for(U i=0;i<n;i++)p[i]=Q(base[act(a,full[i])]);
            perms.insert(p);
        }
        groupMaps.assign(perms.begin(),perms.end());assert(!groupMaps.empty());
        ifstream f(dir+(d==64?"/above.tsv":"/planes.tsv"));assert(f);
        int j,m;Pair z{};
        while(f>>j>>z[0]){
            if(d==128)assert(f>>z[1]);
            assert(f>>m&&m>=0&&m<496);
            if(k==j)assert(supra.emplace(z,m).second);
        }
        assert(f.eof()&&supra.size()==(d==64?2825:29212));
        for(auto& [z,i]:supra)cuts.push_back({z,t.capacity[i]-(d==64?6:4)});
        sort(cuts.begin(),cuts.end(),[](auto l,auto r){return l.second<r.second;});
    }
    bool fixes(const Label& a,const vector<U>& s)const{
        for(U v:s)if(base[act(a,v)])return false;
        return true;
    }
    Label morphism(const vector<U>& s)const{
        assert(s.size()==tab.table[id].size());
        for(auto i=tab.matrices.rbegin();i!=tab.matrices.rend();++i)if(fixes(*i,s))return *i;
        abort();
    }
    int type(int x)const{
        assert(x>0&&x<d);Pair p{1,0};add(p,U(x));
        return supra.at(p);
    }
    template<size_t k> array<Q,k> least(const array<Q,k>& w)const{
        array<Q,k> best=w;
        for(auto& p:groupMaps){
            array<Q,k> v{};for(size_t j=0;j<k;j++)v[j]=p[w[j]];
            if constexpr(k==17)smallOrder(v);else sort(v.begin(),v.end());
            if(v<best)best=v;
        }
        return best;
    }
    template<size_t k> bool passes(const array<Q,k>& w)const{
        Pair a{},b{},c{};
        for(Q x:w){
            if(!has(a,x))add(a,x);
            else if(!has(b,x))add(b,x);
            else if(!has(c,x))add(c,x);
            else return false;
        }
        for(auto& [s,r]:cuts){
            int n=0;
            for(int i=0;i<d/64;i++)n+=popcount(a[i]&s[i])+popcount(b[i]&s[i])+popcount(c[i]&s[i]);
            if(n>r)return false;
        }
        return true;
    }
    template<int k>set<Bundle<k>> read(string path,int tag=-1)const{
        ifstream f(path);assert(f);set<Bundle<k>> out;
        string line;
        while(getline(f,line)){
            istringstream r(line);int id0;assert(r>>id0);
            if(tag!=-1&&tag!=id0)continue;
            assert(id==id0);Bundle<k> w{};
            for(auto& x:w){
                U y;assert(r>>y&&y&&y<512&&full[base[y]]==y);x=Q(base[y]);
            }
            r>>ws;assert(r.eof()&&is_sorted(w.begin(),w.end())&&w==least(w)&&out.insert(w).second);
        }
        assert(f.eof());return out;
    }
};
} // namespace
