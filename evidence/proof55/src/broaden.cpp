// Move the 14+3 labels to the orbit table conventions and check necessary occupancies.
#include "six.hpp"
using namespace m55a;
struct Transform{
    U c;
    Basis from;
    Act map;
    const Above& h;
    Transform(U direction,const Above& coeff):c(direction),h(coeff){
        from.add(4);
        for(U j=1;j<=7;j++)if(!parity(j,c))from.add(j<<6);
        assert(from.rank()==3);
        auto basis=from.terms();
        for(U a:gl)for(U b:gl)for(U t:{0u,1u}){
            map={a,b,t};
            if(all_of(basis.begin(),basis.end(),[&](U u){return !h.H.rem(map.w(u));}))return;
        }
        abort();
    }
    List17 operator()(List17 w)const{
        for(auto& x:w){
            assert(x&&x<64);U z=(x&3)|((x&28)<<1)|((x&32)?bit(6+first(c)):0u);
            x=h.H.encode(map.w(z));assert(x);
        }
        sortShort(w.data(),17);assert(adjacent_find(w.begin(),w.end())!=w.end());
        return h.canonical(w);
    }
};
void process(int id,Above& h,string dir){
    map<U,Transform> change;
    for(U c=1;c<=7;c++)if((c>=4)==(id==413))change.try_emplace(c,c,h);
    set<List17> lists;
    ifstream f(dir+"/broad.tsv");
    assert(f);int n=0;
    U c;while(f>>c){
        List17 w;
        for(auto& x:w)assert(f>>x&&x&&x<64);
        if(change.contains(c)){lists.insert(change.at(c)(w));n++;}
    }
    assert(f.eof()&&n);
    CostTest cost(h);
    int caps=0,accepted=0;
    ofstream out(dir+"/a"+to_string(id)+".tsv");
    for(auto w:lists){
        bool ok=true;
        for(auto [s,k]:h.ids){
            int m=6;
            for(U x:w)m+=in(s,x);
            if(m>cap(k)){ok=false;break;}
        }
        if(!ok)continue;
        caps++;
        L a=0,b=0,e=0;
        for(auto j:w){L r=flag(j);assert(!(r&e));e|=r&b;b|=r&a;a|=r;}
        if(!cost.allows(a,b,e))continue;
        accepted++;
        out<<id;
        for(U v:h.labels(w))out<<" "<<v;
        out<<"\n";
    }
    out.close();assert(out);
    cout<<id<<" raw "<<n<<" canonical "<<lists.size()<<" caps "<<caps<<" passes "<<accepted<<endl;
}
int main(int argc,char**argv){
    assert(argc==4);readrows(argv[1]);general();
    for(int id:{411,413}){
        Above h(argv[2],id);
        process(id,h,argv[3]);
    }
}
