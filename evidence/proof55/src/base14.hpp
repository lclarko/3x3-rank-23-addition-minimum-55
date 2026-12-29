#pragma once
// A single omitted column. The same fourteen-slot seeds used for a pure plane suffice here.
#include "seven.hpp"
using namespace m55a;
L code(U r,U b){L x=0;for(;r;r&=r-1)x|=L(b)<<(9*first(r));return x;}
struct Extra{U t,v,w;};

static vector<Extra> extras(const Terms& a){
    vector<Extra> out;
    L term[14]{};
    for(int i=0;i<14;i++){
        auto [u,v,w]=a[i];
        term[i]=code((w&3)|((w&56)>>1),v);
    }
    L q=0;U t=0;
    for(U j=1;j<bit(14);j++){
        q^=term[first(j)];t^=j&-j;
        assert(q);U w=0,z=0;L x=q;
        while(x){
            U r=first(x)/9,b=(x>>(9*r))&511;
            if(z&&z!=b)break;
            z=b;w|=bit(r);x^=L(b)<<(9*r);
        }
        if(!x){
            assert(code(w,z)==q);
            out.push_back({t,z,(w&3)|((w&28)<<1)});
        }
    }
    return out;
}
