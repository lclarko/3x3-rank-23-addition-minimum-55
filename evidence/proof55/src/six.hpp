#pragma once
#include "space55.hpp"
namespace m55a{
using List17 = array<W,17>;
// The fixed seventeen- and nineteen-entry traversals use the same ascending
// comparison for words and for candidate count / slot pairs. Keep both bounds explicit.
template<class T> inline void sortShort(T* p,int n){
    assert(0<=n&&n<=19);
    for(int i=1;i<n;i++){
        auto item=p[i];int j=i;
        while(j>0&&item<p[j-1]){p[j]=p[j-1];--j;}
        p[j]=item;
    }
}
using Perm = array<W,64>;
using Dyad = pair<U,U>;
using Dyads = vector<Dyad>;
using Multiple = bitset<2079>;
using Matrix = array<W,9>; // rows indexed by A, columns by B
inline Matrix slice(U y){
    Matrix m{};
    for(int i=0;i<9;i++)m[i]=((y>>(3*(i/3)))&7)<<(3*(i%3));
    return m;
}
inline int rank(Matrix m){Basis b;for(U y:m)b.add(y);return b.rank();}
inline void toggle(Matrix& m,U a,U b){for(;a;a&=a-1)m[first(a)]^=b;}
inline vector<Dyad> representatives(){
    bitset<512> seen[512];
    Dyads reps;
    for(U a=1;a<512;a++)for(U b=1;b<512;b++)if(!seen[a][b]){
        reps.emplace_back(a,b);
        for(U g:gl)seen[mul(a,g)].set(mul(inv[g],b));
    }
    assert(reps.size()==2079);return reps;
}
struct Above{
    int id;
    Basis H;
    map<L,int> ids;
    vector<Act> gh;
    vector<Perm> group;
    U ys[64]{};
    Above(string path,int h):id(h),H(basis(orig[h].v)),gh(stabilizer(H)){
        assert(H.rank()==3);
        ifstream f(path);assert(f);
        int a,c;L b;
        while(f>>a>>b>>c)if(a==h)assert(ids.emplace(b,c).second);
        assert(f.eof()&&ids.size()==2825&&ids.at(1)==h);
        for(L s:lattice6())assert(ids.contains(s));
        for(auto g:gh){
            Perm p{};L seen=0;
            for(U x=0;x<64;x++){p[x]=H.encode(g.w(H.lift(x)));seen|=flag(p[x]);}
            assert(seen==~L(0));group.push_back(p);
        }
        for(U y=1;y<512;y++){
            bool ok=true;
            for(U z:orig[id].v)if(parity(y,z))ok=false;
            if(!ok)continue;
            U f=0;
            for(int j=0;j<6;j++)f|=parity(y,H.lift(bit(j)))<<j;
            assert(f&&!ys[f]);ys[f]=y;
        }
        for(int f=1;f<64;f++){
            L s=0;assert(ys[f]);
            for(int x=0;x<64;x++)if(!parity(f,x))s|=flag(x);
            assert(23-cap(ids.at(s))==3*rank3(ys[f]));
        }
    }
    int room(L s)const{return cap(ids.at(s))-6;}
    List17 canonical(List17 w)const{
        assert(w[0]&&is_sorted(w.begin(),w.end()));
        auto l=w;
        for(auto& g:group){
            auto z=w;for(auto& y:z)y=g[y];
            sortShort(z.data(),17);l=min(l,z);
        }
        return l;
    }
    Vec labels(List17 w)const{
        Vec q;for(W y:w)q.push_back(H.lift(y));return q;
    }
};
struct CostTest {
    const Above& h;
    Multiple mask[64][2];
    int base[64];
    L hits[64]{};
    CostTest(const Above& a):h(a){
        auto reps=representatives();
        for(int i=1;i<64;i++){
            Matrix m=slice(h.ys[i]);int r=rank(m);assert(r==3*rank3(h.ys[i]));
            base[i]=r;
            for(int x=1;x<64;x++)if(parity(x,i))hits[i]|=flag(x);
            int j=0;
            for(auto [u,v]:reps){
                auto n=m;toggle(n,u,v);int t=rank(n);
                assert(r-1<=t&&t<=r+1);
                mask[i][0][j]=(t==r-1);mask[i][1][j]=(t<=r);
                j++;
            }
        }
    }
    // Every slot hitting a slice must allow deletion of one dyad.
    bool allows(L pos,L two,L three)const{
        Multiple slots[64];L used=0;
        for(int j=1;j<64;j++){
            L m=hits[j];
            int slack=popcount(pos&m)+popcount(two&m)+popcount(three&m)-base[j];
            assert(slack>=0);
            if(slack>=2)continue;
            for(L t=pos&m;t;t&=t-1){
                U k=first(t);
                if(in(used,k))slots[k]&=mask[j][slack];
                else{slots[k]=mask[j][slack];used|=flag(k);}
                if(slots[k].none())return false;
            }
        }
        return true;
    }
};
} // namespace m55a
