// Certify the orbit partition, all incidence questions, and enumerate all H superspaces.
#include "seven.hpp"
using namespace m55a;
unordered_map<U,int> owner;
set<int> query_dims;
void ask(const Basis& b){owner.emplace(b.key(),-1);query_dims.insert(b.rank());}
int get(const Basis& b){int k=owner.at(b.key());assert(k>=0);return k;}
Basis extend(Basis b,L s){
    const Basis h=b;
    for(;s;s&=s-1)b.add(h.lift(first(s)));
    return b;
}
int main(int argc,char**argv){
    assert(argc==3);
    readrows(argv[1]);general();
    vector<L> lat=lattice6();
    for(int id:hlist){
        auto H=basis(orig[id].v);
        for(L s:lat)ask(extend(H,s));
        auto m=span(orig[id].v);
        for(U f=1;f<8;f++){
            Basis k;for(U i=0;i<8;i++)if(!parity(i,f))k.add(m[i]);
            assert(k.rank()==2);ask(k);
        }
    }
    for(int id=478;id<=483;id++)for(U i=1;i<128;i++){
        Basis k=basis(orig[id].v);
        assert(k.rank()==2);
        assert(k.add(k.lift(i)));ask(k);
    }
    auto fine=lattice7();
    auto lift=[&](int id,const Vec& b){
        Basis k=basis(orig[id].v),l=k;
        for(U u:b)assert(l.add(k.lift(u)));
        return l;
    };
    for(int id=478;id<=483;id++)for(auto& z:fine)ask(lift(id,z.second));
    // Build action tables once. No price or threshold is involved.
    vector<array<W,512>> maps;maps.reserve(56448);
    for(U a:gl)for(U b:gl)for(U t=0;t<=1;t++){
        Act g{a,b,t};auto& p=maps.emplace_back();bitset<512> seen;
        for(U z=0;z<512;z++){U y=g.w(z);p[z]=y;seen.set(y);}
        assert(seen.all());
    }
    assert(maps.size()==56448);
    long long sizes[10]{},counts[10]{};
    int limits[10]{};
    set<U> reps;
    ofstream catalog(string(argv[2])+"/orbits.tsv");assert(catalog);
    for(int id=0;id<496;id++){
        auto& a=orig[id];
        int d=a.v.size();Basis e=basis(a.v);
        int stab=0;U key=e.key(),least=key;
        for(const auto& p:maps){
            Basis b;
            for(U u:a.v)assert(b.add(p[u]));
            U image=b.key();least=min(least,image);stab+=image==key;
            auto spot=owner.find(image);
            if(spot!=owner.end()){
                assert(spot->second<0||spot->second==id);spot->second=id;
            }
        }
        assert(stab>0&&56448%stab==0&&reps.insert(least).second);
        int n=56448/stab;
        sizes[d]+=n;counts[d]++;limits[d]=max(limits[d],cap(id));
        catalog<<id<<" "<<d<<" "<<least<<" "<<stab<<" "<<n<<" "<<a.lb<<" "<<a.cap<<" "<<cap(id)<<"\n";
    }
    catalog.close();assert(catalog);
    for(auto [k,id]:owner)assert(id>=0);
    for(int i=0;i<=9;i++){
        cout<<"dimension "<<i<<" orbits "<<counts[i]<<" spaces "<<sizes[i]<<" cap "<<limits[i]<<"\n";
        assert(sizes[i]==gauss(9,i));
    }
    set<int> expected(begin(hlist),end(hlist)),found;
    for(int id=0;id<496;id++)if(orig[id].v.size()==3&&cap(id)>=6)found.insert(id);
    assert(expected==found);
    for(int id=478;id<=483;id++){
        map<int,int> freq;
        for(U z=1;z<128;z++){
            Basis k=basis(orig[id].v);k.add(k.lift(z));
            int j=get(k); if(cap(j)>=6)freq[j]++;
        }
        cout<<"K "<<id<<" H";for(auto [j,n]:freq)cout<<" "<<j<<"x"<<n;cout<<"\n";
    }
    ofstream file(string(argv[2])+"/above.tsv");assert(file);
    for(int id:hlist){
        auto h=basis(orig[id].v);
        auto m=span(orig[id].v);
        cout<<"H "<<id<<" planes";
        for(U f=1;f<8;f++){
            Basis k;
            for(U j=0;j<8;j++)if(!parity(f,j))k.add(m[j]);
            cout<<" "<<f<<"="<<get(k);
        }
        map<int,int> freq;
        for(auto s:lat){
            int j=get(extend(h,s));
            file<<id<<" "<<s<<" "<<j<<"\n";
            if(popcount(s)==2&&cap(j)>=8)freq[j]++;
        }
        cout<<" D";for(auto [k,n]:freq)cout<<" "<<k<<"x"<<n;cout<<"\n";
    }
    file.close();assert(file);
    ofstream planes(string(argv[2])+"/planes.tsv");assert(planes);
    for(int k=0;k<496;k++)if(orig[k].v.size()==2)assert((cap(k)>=4)==(k>=478&&k<=483));
    for(int k=478;k<=483;k++)for(auto& [s,b]:fine)
        planes<<k<<" "<<s.a<<" "<<s.b<<" "<<get(lift(k,b))<<"\n";
    planes.close();assert(planes);
    cout<<"PASS "<<owner.size()<<" incidence keys and "<<reps.size()<<" orbit representatives\n";
}
