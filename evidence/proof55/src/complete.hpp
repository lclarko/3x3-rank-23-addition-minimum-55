#pragma once
#include "six.hpp"
namespace m55a {
using Term=array<U,3>;
using Terms=vector<Term>;
inline U proj(U x,const Matrix& m){
    U y=0;for(;x;x&=x-1)y^=m[first(x)];return y;
}
inline U outer(U a,U b){return ((a&1)?b:0)|((a&2)?b<<3:0)|((a&4)?b<<6:0);}
inline Matrix transpose9(const Matrix& m){
    Matrix t{};for(int i=0;i<9;i++)for(U u=m[i];u;u&=u-1)t[first(u)]|=bit(i);
    return t;
}
inline bool check(const Terms& a,const Basis& killed){
    for(auto [u,v,w]:a)if(!u||!v||!w||u>511||v>511||w>511)return false;
    for(int i=0;i<9;i++)for(int j=0;j<9;j++){
        U w=i%3==j/3?bit(i/3*3+j%3):0;
        for(auto [u,v,c]:a)if((u&bit(i))&&(v&bit(j)))w^=c;
        if(killed.rem(w))return false;
    }
    return true;
}
inline U dual(U f,const Vec& v){
    for(U y=1;y<512;y++){
        U a=0;
        for(U j=0;j<v.size();j++)a|=parity(y,v[j])<<j;
        if(a==f)return y;
    }
    abort();
}
inline U insertions(const Terms& t,U y){
    U m=0;for(U j=0;j<t.size();j++)if(parity(t[j][2],y))m|=bit(j);return m;
}
inline Matrix residual(const Terms& t,U y,U mask){
    Matrix m=slice(y);
    for(U q=mask;q;q&=q-1){auto [a,b,w]=t.at(first(q));toggle(m,a,b);}
    return m;
}
using Two=array<Dyad,2>;
inline array<Two,3> ways2(const Matrix& m){
    // Unordered bases of the row space, with the associated dual columns.
    auto s=span([&](){Basis b;for(auto x:m)b.add(x);return b.terms();}());assert(s.size()==4);
    array<Two,3> z;int k=0;
    for(int i=1;i<4;i++)for(int j=i+1;j<4;j++){
        U u=0,v=0;
        for(int r=0;r<9;r++){
            if(m[r]==s[i]||m[r]==(s[i]^s[j]))u|=bit(r);
            if(m[r]==s[j]||m[r]==(s[i]^s[j]))v|=bit(r);
        }
        Matrix w{};toggle(w,u,s[i]);toggle(w,v,s[j]);assert(w==m&&u&&v&&u!=v);
        z[k++]={Dyad{u,s[i]},Dyad{v,s[j]}};
    }
    return z;
}
inline void append2(Terms& a,U w,Two pair){
    for(auto [u,v]:pair)a.push_back({u,v,w});
}
struct Affine{
    U rows[24]{},rhs[24]{},piv=0;
    bool eq(U x,U y){
        while(x){
            int i=hi(x);
            if(!rows[i]){
                for(U z=x&piv;z;z=x&piv){int j=hi(z);x^=rows[j];y^=rhs[j];}
                for(U z=piv;z;z&=z-1){
                    int j=first(z);if(rows[j]&bit(i)){rows[j]^=x;rhs[j]^=y;}
                }
                piv|=bit(i);rows[i]=x;rhs[i]=y;return true;
            }
            x^=rows[i];y^=rhs[i];
        }
        return !y;
    }
    template<class F> void each(U n,F apply)const{
        U p=0;
        for(U z=piv;z;z&=z-1)if(rhs[first(z)])p|=z&-z;
        U ker[24],d=0;
        for(U z=(bit(n)-1)^piv;z;z&=z-1){
            U x=z&-z;
            for(U q=piv;q;q&=q-1)if(rows[first(q)]&x)x|=q&-q;
            ker[d++]=x;
        }
        apply(p);
        for(U i=1;i<bit(d);i++){p^=ker[first(i)];apply(p);}
    }
};
inline Vec masks2(const Terms& t,U y,Dyad adjust={0,0}){
    // A kernel of codimension <=2 meets the fixed 4-space in dimension >=2.
    // All 35 reduced planes in it are tried, with all affine solutions.
    static const array<U,4> probe={0x137,0x0c3,0x19a,0x025};
    static const Vec projections=span(Vec(probe.begin(),probe.end()));
    static const bool tested=basis(Vec(probe.begin(),probe.end())).rank()==4;
    assert(tested&&t.size()<=23);
    U rows[16][9]{},rhs[16];
    auto target=slice(y);toggle(target,adjust.first,adjust.second);
    for(int j=1;j<16;j++){
        U x=projections[j];rhs[j]=proj(x,target);
        for(U i=0;i<t.size();i++)if(parity(t[i][0],x))
            for(U m=t[i][1];m;m&=m-1)rows[j][first(m)]|=bit(i);
    }
    Vec answer;
    auto add=[&](Affine& sys,int i){
        for(int k=0;k<9;k++)if(!sys.eq(rows[i][k],(rhs[i]>>k)&1))return false;
        return true;
    };
    for(int a=1;a<16;a++){
        Affine sys;if(!add(sys,a))continue;
        for(int b=a+1;b<16;b++)if(b<(a^b)){
            auto ext=sys;if(!add(ext,b))continue;
            ext.each(t.size(),[&](U mask){
                auto r=residual(t,y,mask);toggle(r,adjust.first,adjust.second);
                assert(!proj(projections[a],r)&&!proj(projections[b],r));
                if(rank(r)<=2)answer.push_back(mask);
            });
        }
    }
    sort(answer.begin(),answer.end());
    answer.erase(unique(answer.begin(),answer.end()),answer.end());
    return answer;
}
inline U individual(const Terms& t,const Vec& v,U live,bool grouped){
    // For each probe restrict A or B to a three-space. Test membership only.
    vector<U> groups(t.size());U y[8]{};
    for(U i=0;i<t.size();i++)for(U j=0;j<t.size();j++)
        if(i==j||(grouped&&t[i][2]==t[j][2]))groups[i]|=bit(j);
    for(U z=live;z;z&=z-1)y[first(z)]=dual(first(z),v);
    for(int r=0;r<2;r++)for(U a=1;a<8&&live;a++){
        U good=0;
        for(U z=1;z<8&&live!=good;z++){
            U probe=r?outer(z,a):outer(a,z),hit=0;
            for(U i=0;i<t.size();i++)if(parity(probe,t[i][r]))hit|=groups[i];
            Basis b;
            for(U l=hit;l;l&=l-1)b.add(t[first(l)][1-r]);
            for(U l=live&~good;l;l&=l-1){
                U k=first(l),s=y[k];U x=r?outer(vm(a,tr(s)),z):outer(z,vm(a,s));
                if(!b.rem(x))good|=bit(k);
            }
        }
        live&=good;
    }
    return live;
}
inline int dim(U mask){Basis b;for(;mask;mask&=mask-1)b.add(first(mask));return b.rank();}
inline bool feasible(const Terms& a,int n){return a.size()==size_t(n)&&n<24;}
inline Terms readTerms(istringstream& row,int n){
    Terms a(n);for(auto& t:a)for(auto& x:t)assert(row>>x&&x&&x<512);
    string more;assert(!(row>>more));
    return a;
}
inline void put(ostream& out,const Terms& a){
    for(auto& t:a)for(U x:t)out<<" "<<x;
    out<<"\n";
}
template<class F> inline void restore_pairs(Terms& a,F fn,size_t j=0){
    if(j==a.size()){fn(a);return;}
    if(j+1==a.size()||a[j][2]!=a[j+1][2]){restore_pairs(a,fn,j+1);return;}
    assert(j+2==a.size()||a[j][2]!=a[j+2][2]);
    auto m=a[j],n=a[j+1];
    Matrix t{};toggle(t,m[0],m[1]);toggle(t,n[0],n[1]);
    for(auto d:ways2(t)){
        for(int k=0;k<2;k++)a[j+k]={d[k].first,d[k].second,m[2]};
        restore_pairs(a,fn,j+2);
    }
    a[j]=m;a[j+1]=n;
}
} // namespace m55a
