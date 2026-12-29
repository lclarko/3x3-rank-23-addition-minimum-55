// Independent chart traversal. Use the rooted exchange tree of a representable matroid.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include <unordered_set>
#ifdef NDEBUG
#error assertions required
#endif
namespace pivots {
using namespace std;
using U=unsigned;
using L=uint64_t;
inline U bit(int i){return 1u<<i;}
inline int lo(U x){return countr_zero(x);}
inline U first(U x){return x&-x;}
inline U par(U x,U y){return popcount(x&y)&1;}
template<int width> inline L rectangle(U a,U b){
    L x=0;
    while(a){x|=L(b)<<(width*lo(a));a-=first(a);}
    return x;
}
struct Labels{U a[14],r[14],v[14];};
struct Tree{
    // Position j initially holds root element j. Each exchange puts a non-root element in a root position.
    struct State{
        U available,root;
        U coordinates[32],where[14],v[14];
    };
    U n,base[32]{},code[32]{},nv=0,index;
    L visited=0;
    U piv[30]{},tag[30]{};
    U solve(U z,bool select){
        U q=0;
        while(z){
            int i=lo(z);
            if(!piv[i]){
                assert(select&&nv<14);
                piv[i]=z;tag[i]=q^bit(nv++);
            }
            z^=piv[i];q^=tag[i];
        }
        return q;
    }
    void read(string line){
        int group;istringstream in(line);
        assert(in>>index>>group>>n&&group>0&&n>=14&&n<=31);
        for(U i=0;i<n;i++){
            assert(in>>code[i]&&code[i]>64&&code[i]<2048&&(code[i]&63));
            if(i)assert(code[i]>code[i-1]);
            base[i]=rectangle<6>(code[i]>>6,code[i]&63);
        }
        in>>ws;assert(in.eof());
    }
    State start(){
        State s{};
        for(int i=n-1;i>=0;i--){
            U prev=nv;
            U c=s.coordinates[i]=solve(base[i],true);
            if(prev!=nv){
                assert(c==bit(prev));s.where[prev]=i;
            }else s.available|=bit(i);
        }
        assert(nv==14);s.root=bit(14)-1;
        U values[9]{};
        for(int j=0;j<9;j++){
            // B is in column order, row 0 lacks the last output cell.
            for(int r=0;r<2;r++){
                int col=j/3,inner=j%3;
                if(!r&&col==2)continue;
                values[j]|=bit(6*(2*r+col)+3*r+inner);
            }
            U indices=solve(values[j],false);
            for(U q=indices;q;q-=first(q))s.v[lo(q)]|=bit(j);
        }
        for(U i=0;i<n;i++){
            U x=0;for(U j=s.coordinates[i];j;j-=first(j))x^=base[s.where[lo(j)]];
            assert(x==base[i]);
        }
        return s;
    }
    template<class T> void walk(const State& s,U before,T& proc){
        Labels row{};
        for(int i=0;i<14;i++){
            U w=code[s.where[i]];
            row.a[i]=w&63;row.r[i]=w>>6;row.v[i]=s.v[i];
        }
        ++visited;proc(index,row);
        // Parent adds the first missing root, removing the smallest non-root in its circuit.
        // In a child the new member and all old support members other than the exchanged one
        // form exactly the expansion of the missing root. Thus this test gives each child once.
        for(U rem=s.available;rem;rem-=first(rem)){
            int j=lo(rem);
            U support=s.coordinates[j];
            bool ok=true;
            for(U q=support&~s.root;q;q-=first(q))if(s.where[lo(q)]<U(j)){ok=false;break;}
            if(!ok)continue;
            for(U q=support&s.root&(bit(before)-1);q;q-=first(q)){
                int i=lo(q);
                State c=s;c.available^=bit(j);c.where[i]=j;c.root^=bit(i);
                for(U t=support^bit(i);t;t-=first(t))c.v[lo(t)]^=s.v[i];
                for(U t=c.available;t;t-=first(t)){
                    U& a=c.coordinates[lo(t)];
                    if(a&bit(i))a^=support^bit(i);
                }
                walk(c,i,proc);
            }
        }
    }
    template<class T> void each(T& proc){auto root=start();walk(root,14,proc);}
};
struct Kernel{
    L elem[54]{};
    U track[54]{},generators[14]{},count=0;
    void put(L x,U y){
        while(x){
            int j=countr_zero(x);
            if(!elem[j]){elem[j]=x;track[j]=y;return;}
            x^=elem[j];y^=track[j];
        }
        assert(y);generators[count++]=y;
    }
    bool represent(L x,U& y)const{
        y=0;
        while(x){
            int j=countr_zero(x);if(!elem[j])return false;
            y^=track[j];x^=elem[j];
        }
        return true;
    }
    template<class T> void all(U y,T act)const{
        U mask[64]{};
        if(count<=6){
            for(U j=0;j<bit(count);j++){
                if(j)mask[j]=mask[j-first(j)]^generators[lo(j)];
                act(y^mask[j]);
            }
        }else{
            act(y);
            for(U j=1;j<bit(count);j++){y^=generators[lo(j)];act(y);}
        }
    }
};
struct Little{
    U row[9]{};
    void add(U x){
        while(x){
            int j=lo(x);if(!row[j]){row[j]=x;return;}
            x^=row[j];
        }
    }
    bool has(U x)const{
        while(x){int j=lo(x);if(!row[j])return false;x^=row[j];}
        return true;
    }
};
} // namespace pivots
