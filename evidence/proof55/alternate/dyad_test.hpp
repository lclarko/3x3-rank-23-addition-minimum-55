#pragma once
// Direct image/transpose-image criterion. For each scalar slice, check every nonzero pair.
// Compress possibilities only after confirming identical decisions within each bin.
#include "independent.hpp"
#include <bitset>
namespace checkgeom{
using Dset=bitset<2079>;
inline U trans(U x){
    U a=0;for(;x;x=remove(x))a|=bit(3*(group(x)%3)+group(x)/3);
    return a;
}
inline U prod(U a,U b){
    U r=0;
    for(;a;a=remove(a))r^=((b>>(3*(group(a)%3)))&7)<<(3*(group(a)/3));
    return r;
}
inline U rows(U x){
    U s=1;
    for(int j=0;j<3;j++,x>>=3)for(U a=s;a;a=remove(a))s|=bit(group(a)^(x&7));
    return s;
}
struct SingleStep{
    int rank=0;
    Dset tight,spare;
    explicit SingleStep()=default;
};
struct Tests{
    SingleStep tests[512];
    U types[512][512]{};
    Tests(){
        map<tuple<U,U,U>,U> n;
        for(U x=1;x<512;x++)for(U y=1;y<512;y++)
            types[x][y]=n.emplace(tuple{rows(trans(x)),rows(y),prod(x,y)},U(n.size())).first->second;
        assert(n.size()==2079);
    }
    const SingleStep& at(U m){
        assert(m>0&&m<512);
        auto& z=tests[m];
        if(z.rank)return z;
        int right[512],left[512];fill_n(right,512,-1);fill_n(left,512,-1);
        for(U i=0;i<512;i++){
            // Scalar is <A, m B^T> = <B, A^T m>.
            right[prod(m,trans(i))]=int(i);
            left[prod(trans(i),m)]=int(i);
        }
        int r=count_if(right,right+512,[](int a){return a>=0;});
        assert(r==count_if(left,left+512,[](int a){return a>=0;})&&has_single_bit(U(r)));
        z.rank=countr_zero(U(r));assert(z.rank==3*countr_zero(U(popcount(rows(m)))));
        int flags[2079];fill_n(flags,2079,-1);
        for(U x=1;x<512;x++)for(U y=1;y<512;y++){
            int q=(right[x]>=0||left[y]>=0);
            if(right[x]>=0&&left[y]>=0){
                auto v=dot(U(right[x]),y);assert(v==dot(U(left[y]),x));q+=v;
            }
            U k=types[x][y];assert(flags[k]==-1||flags[k]==q);flags[k]=q;
        }
        for(int j=0;j<2079;j++){
            assert(flags[j]>=0);z.tight[j]=flags[j]==2;z.spare[j]=flags[j]>0;
        }
        return z;
    }
};
struct Allowed{
    const Space& s;
    Pair seen[128]{};
    const SingleStep* tab[128]{};
    explicit Allowed(const Space& space,Tests& t):s(space){
        for(int j=1;j<s.d;j++){
            for(int i=1;i<s.d;i++)if(dot(i,j))add(seen[j],i);
            tab[j]=&t.at(s.masks[j]);
        }
    }
    // Check one label at a time. A passing input pair must work on all seeing probes.
    template<size_t k> bool pass(const array<Q,k>& w)const{
        Pair a{},b{},c{};
        for(U x:w){
            if(!has(a,x))add(a,x);
            else if(!has(b,x))add(b,x);
            else{assert(!has(c,x));add(c,x);}
        }
        U tight[128],one[128],nt=0,ns=0;
        for(int m=1;m<s.d;m++){
            int hits=0;
            for(int j=0;j<s.d/64;j++){
                L q=seen[m][j];
                hits+=popcount(q&a[j])+popcount(q&b[j])+popcount(q&c[j]);
            }
            int slack=hits-tab[m]->rank;assert(slack>=0);
            if(!slack)tight[nt++]=m;
            if(slack==1)one[ns++]=m;
        }
        for(U x:w){
            Dset v;v.set();
            for(U j=0;j<nt;j++)if(dot(tight[j],x))v&=tab[tight[j]]->tight;
            if(v.none())return false;
            for(U j=0;j<ns;j++)if(dot(one[j],x))v&=tab[one[j]]->spare;
            if(v.none())return false;
        }
        return true;
    }
};
} // namespace
