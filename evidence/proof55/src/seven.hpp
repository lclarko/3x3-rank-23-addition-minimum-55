#pragma once
#include "complete.hpp"
namespace m55a{
struct Sub{
    L a=0,b=0;
    void set(U x){assert(x<128);(x<64?a:b)|=flag(x%64);}
    bool test(U x)const{return in(x<64?a:b,x%64);}
    int size()const{return popcount(a)+popcount(b);}
    bool operator<(const Sub& s)const{return pair(a,b)<pair(s.a,s.b);}
    bool operator==(const Sub& s)const{return a==s.a&&b==s.b;}
};
inline vector<pair<Sub,Vec>> lattice7(){
    vector<pair<Sub,Vec>> lattice;
    set<Sub> check;
    int counts[8]{};
    for(U piv=0;piv<128;piv++){
        Vec rows;vector<pair<int,int>> slots;
        for(U j=0;j<7;j++)if(piv&bit(j)){
            for(U i=0;i<j;i++)if(!(piv&bit(i)))slots.emplace_back(rows.size(),i);
            rows.push_back(bit(j));
        }
        for(U u=0;u<bit(slots.size());u++){
            Vec b=rows;for(U z=u;z;z&=z-1){
                auto [r,c]=slots[first(z)];b[r]|=bit(c);
            }
            Sub s;for(U y:span(b))s.set(y);
            assert(s.size()==int(bit(rows.size()))&&check.insert(s).second);
            lattice.emplace_back(s,b);counts[rows.size()]++;
        }
    }
    for(int i=0;i<=7;i++)assert(counts[i]==gauss(7,i));
    assert(lattice.size()==29212);
    return lattice;
}
using List19=array<W,19>;
inline vector<array<U,9>> grids(){
    vector<array<U,3>> t;
    for(U i=1;i<8;i++)for(U j=i+1;j<8;j++)for(U k=j+1;k<8;k++)if(i^j^k)t.push_back({i,j,k});
    assert(t.size()==28);
    vector<array<U,9>> g;
    for(auto& a:t)for(auto& b:t){
        array<U,9> f;int n=0;
        for(U x:a)for(U y:b)f[n++]=outer(x,y);
        g.push_back(f);
    }
    assert(g.size()==784);return g;
}
struct Seven{
    int id;
    Basis K;
    vector<pair<Sub,int>> spaces;
    vector<array<W,128>> perm;
    U type[128]{},ys[128]{};
    vector<array<U,9>> banks;
    Seven(string path,int k):id(k),K(basis(orig[k].v)){
        assert(K.rank()==2&&cap(k)==4);
        ifstream f(path);assert(f);
        Sub s;int a,b;
        map<Sub,int> all;
        while(f>>a>>s.a>>s.b>>b)if(a==id){
            assert(0<=b&&b<496&&cap(b)>=4);
            assert(all.emplace(s,b).second);
            if(s.size()==2){
                int j=0;
                for(int y=1;y<128;y++)if(s.test(y))j=y;
                assert(j&&!type[j]);type[j]=b;
            }
        }
        assert(f.eof()&&all.size()==29212);
        for(auto& z:lattice7())spaces.emplace_back(z.first,all.at(z.first));
        set<array<W,128>> g;
        for(auto& t:stabilizer(K)){
            array<W,128> p;Sub u;
            for(int j=0;j<128;j++){
                p[j]=K.encode(t.w(K.lift(j)));u.set(p[j]);
                assert(type[j]==type[p[j]]);
            }
            assert(u.size()==128);
            if(g.insert(p).second)perm.push_back(p);
        }
        for(U y=1;y<512;y++){
            if(parity(y,orig[k].v[0])||parity(y,orig[k].v[1]))continue;
            U f=0;for(int i=0;i<7;i++)f|=parity(y,K.lift(bit(i)))<<i;
            assert(f&&!ys[f]);ys[f]=y;
        }
        for(int i=1;i<128;i++)assert(ys[i]&&type[i]);
        set<array<U,9>> grids_seen;
        for(auto& grid:grids()){
            for(auto& x:grid)x=K.encode(x);
            sort(grid.begin(),grid.end());
            if(grids_seen.insert(grid).second)banks.push_back(grid);
        }
    }
    List19 least(const List19& w)const{
        List19 best=w;
        sort(best.begin(),best.end());
        for(auto& p:perm){
            List19 v;
            for(int j=0;j<19;j++)v[j]=p[w[j]];
            sort(v.begin(),v.end());best=min(best,v);
        }
        assert(best[0]&&best.back()<128);return best;
    }
};
inline Basis hyper(const Vec& v,U f){
    Vec w=span(v);
    Basis k;for(U i=1;i<w.size();i++)if(!parity(f,i))k.add(w[i]);
    return k;
}
inline pair<int,Act> whichK(int h,U f){
    auto K=hyper(orig[h].v,f);
    auto z=K.terms();assert(z.size()==2);
    map<U,int> where;
    for(int k=478;k<=491;k++)where[basis(orig[k].v).key()]=k;
    for(U a:gl)for(U b:gl)for(U t:{0u,1u}){
        Act g{a,b,t};
        Basis m;m.add(g.w(z[0]));m.add(g.w(z[1]));
        auto it=where.find(m.key());
        if(it!=where.end())return {it->second,g};
    }
    abort();
}
} // namespace m55a
