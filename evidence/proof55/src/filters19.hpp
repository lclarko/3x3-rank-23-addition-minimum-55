#pragma once
// All 19-position output lists from the five 17-position routes.
// Initial groups are used only to bound the possible selectors. Forget their input factors.
#include "seven.hpp"
using namespace m55a;
struct Local{
    const Seven& k;
    int base[128]{};
    U hits[128][128]{};
    Multiple masks[128][2];
    explicit Local(const Seven& t):k(t){
        Dyads d=representatives();
        for(U i=1;i<128;i++){
            Matrix m=slice(k.ys[i]);base[i]=m55a::rank(m);
            for(U j=1;j<128;j++)hits[i][j]=parity(i,j);
            for(U p=0;p<d.size();p++){
                auto [u,v]=d[p];Matrix b=m;toggle(b,u,v);
                int delta=m55a::rank(b)-base[i];
                assert(-1<=delta&&delta<=1);
                masks[i][0][p]=delta<0;masks[i][1][p]=delta<=0;
            }
        }
    }
    bool ok(const List19& a)const{
        Multiple eligible[19];
        U seen=0;
        for(int i=1;i<128;i++){
            int slack=-base[i];
            for(U x:a)slack+=hits[i][x];
            assert(slack>=0);
            if(slack>1)continue;
            for(int j=0;j<19;j++)if(hits[i][a[j]]){
                if(seen&bit(j))eligible[j]&=masks[i][slack];
                else{seen|=bit(j);eligible[j]=masks[i][slack];}
                if(eligible[j].none())return false;
            }
        }
        return true;
    }
};
// A single double requires 22 distinct targets. Every input is a target,
// and no nontarget gate fits. This test is used only for the second step
// of this case. The rank-one singleton and two-double tests run on all lists.
inline bool triangle(const Seven& k,const List19& a){
    int m[128]{};
    for(U x:a)m[x]++;
    for(auto& z:k.banks){
        bool ok=true;
        for(int i=0,j;i<9;i=j){
            j=i+1;while(j<9&&z[i]==z[j])j++;
            if(j-i>(z[i]?m[z[i]]:2)){ok=false;break;}
        }
        if(!ok)continue;
        Sub start;Vec w;
        for(U x:z)if(x&&!start.test(x)){start.set(x);w.push_back(x);}
        for(U j=0;j<w.size();j++)for(U x:a)if(!start.test(x)&&start.test(x^w[j])){
            start.set(x);w.push_back(x);
        }
        if(all_of(a.begin(),a.end(),[&](U x){return start.test(x);}))return true;
    }
    return false;
}
