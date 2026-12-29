// Adapted from main/bridge.cpp. Both corner cases, with the required right-kernel test at 479.
// Reconstruct the three omitted positions for the nonpure 411 and 413 branches.
// Input is only the listing of 58 charts. No counts or retained labels are read.
// Outputs the lists and the first full construction record for each list.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <unordered_map>
#include <utility>
#ifdef __APPLE__
#include <pthread/qos.h>
#endif
#ifdef NDEBUG
#error This verifier requires assertions
#endif
using namespace std;
using U=unsigned;
using B=uint64_t;
constexpr U one(int j){return 1u<<j;}
constexpr int lead(B x){return int(bit_width(x))-1;}
constexpr int par(U x){return popcount(x)%2;}
template<int width> B tensor(U a,U b){
    B v=0;
    while(a){v|=B(b)<<(width*countr_zero(a));a&=a-1;}
    return v;
}
constexpr int pv(U c){return c&4?2:c&1?0:1;}
struct Span{
    U a[9]{};
    bool add(U x){
        while(x){int i=lead(x);if(!a[i]){a[i]=x;return true;}x^=a[i];}
        return false;
    }
    bool has(U x)const{
        while(x){int i=lead(x);if(!a[i])return false;x^=a[i];}
        return true;
    }
};
U plane[8][8],delta[8][512],score[8][512],allowed[8],col[512][3],rank1line[512];
void setup(){
    for(U c=1;c<8;c++){
        for(U z=1;z<8;z++){
            U a=tensor<3>(c,z);
            plane[c][z]=a;delta[c][a]=z;rank1line[a]=one(c);
        }
        for(U h=1;h<8;h++)if(!(h>>pv(c)&1))allowed[c]|=one(h);
        assert(popcount(allowed[c])==3);
    }
    for(U w=0;w<512;w++){
        Span columns;int rank=0;
        for(int i=0;i<3;i++){
            col[w][i]=(w>>i&1)|(w>>(i+2)&2)|(w>>(i+4)&4);
            rank+=columns.add(col[w][i]);
        }
        for(int c=1;c<8;c++)
            score[c][w]=8*(rank-columns.has(c))+2*rank+((w&448)!=0);
    }
}
using Words=array<uint8_t,17>;
struct Hasher{
    size_t operator()(const Words&w)const{
        B v=371;for(auto x:w)v=(v*101)^x;return v;
    }
};
struct Extra{U mask,x,y,bit,z;}; // basis coordinates, projected R, packed V, lift bit, response direction
struct Proof{U chart,basis,bits;Extra p,q,r;U subset,h;};
struct Count{B projected=0,retainedBits=0,sets=0,success=0,collide=0;};
static Count counts[8];
static unordered_map<Words,Proof,Hasher> proofs[8];
static B nbase=0;
struct Point{U mask,x,y;};
struct Work{
    U chart,index;
    U R[14],V[14],U0[14];
    // Q maps x tensor y to its residue modulo the fourteen R_i tensor V_i
    // and, if zero, the unique coefficient mask for that elementary pair.
    static constexpr B LOW=(B(1)<<45)-1;
    B table[45]{},syndrome[32][9];
    vector<Point> elems;
    vector<Point> pending[8];
    U used[8]{};
    U dual[14]{};
    vector<Extra> extra;
    void complement(){
        fill_n(table,45,0);
        for(int i=0;i<14;i++){
            B a=tensor<9>(R[i],V[i])|(B(1)<<(45+i));
            while(a&LOW){
                int p=lead(a&LOW);
                if(table[p])a^=table[p];else{table[p]=a;break;}
            }
            assert(a&LOW);
        }
        B image[45]{};
        for(int i=0;i<45;i++){
            if(!table[i])image[i]=B(1)<<i;
            else{
                B u=table[i]^(B(1)<<i);
                image[i]=u&~LOW;
                for(u&=LOW;u;u&=u-1)image[i]^=image[countr_zero(u)];
            }
        }
        fill_n(syndrome[0],9,0);
        for(int x=1;x<32;x++){
            B p[45]{},ker[9]{};int d=0;
            for(int j=0;j<9;j++){
                B a=syndrome[x][j]=syndrome[x&(x-1)][j]^image[9*countr_zero(U(x))+j];
                // The V bits are stored separately to avoid wide-word assumptions.
                U v=one(j);
                while(a&LOW){
                    int l=lead(a&LOW);
                    if(!p[l]){p[l]=a;fields[l]=v;break;}
                    a^=p[l];v^=fields[l];
                }
                if(!(a&LOW))ker[d++]=(a>>45)|(B(v)<<14);
            }
            for(U t=one(d)-1;t;t--){
                U q=0;
                for(U k=t;k;k&=k-1)q^=ker[countr_zero(k)];
                U m=q&16383,v=q>>14;assert(m&&v);
                assert(evalpair(m)==tensor<9>(x,v));
                elems.push_back({m,U(x),v});
            }
        }
        assert(elems.size()>=14);
    }
    U fields[45];
    B evalpair(U m)const{
        B v=0;
        while(m){int i=countr_zero(m);v^=tensor<9>(R[i],V[i]);m&=m-1;}
        return v;
    }
    // Collect every c for which the second-factor span contains F_c(z) for some nonzero z.
    U directions(U m)const{
        if(has_single_bit(m))return rank1line[V[countr_zero(m)]];
        Span s;U a[512];a[0]=0;int n=1;U result=0;
        for(;m;m&=m-1){
            U x=V[countr_zero(m)];
            if(!s.add(x))continue;
            for(int j=0;j<n;j++){a[j+n]=x^a[j];result|=rank1line[a[j+n]];}
            n*=2;
        }
        return result;
    }
    void collect(){
        fill_n(used,8,0);
        for(auto&v:pending)v.clear();
        for(Point a:elems){
            for(U s=directions(a.mask);s;s&=s-1){
                U c=countr_zero(s);
                bool minimal=true;
                for(U t=a.mask;t;t&=t-1)if(score[c][V[countr_zero(t)]]<score[c][a.y]){minimal=false;break;}
                if(!minimal)continue;
                used[c]|=a.mask;
                pending[c].push_back(a);
            }
        }
    }
    bool possible(U c)const{
        Span s;
        for(int j=0;j<3;j++)s.add(plane[c][one(j)]);
        for(U i=used[c];i;i&=i-1)s.add(V[countr_zero(i)]);
        for(U hs=allowed[c];hs;hs&=hs-1)
            for(int a=1;a<8;a++)if(s.has(plane[countr_zero(hs)][a]))return true;
        return false;
    }
    // On each top input row and each of the 3 inner coordinates of B,
    // impose that the vector of column responses belongs to the line <c>.
    // The 36 row equations are reduced in the original 14 lift bits.
    int masks(U c,U*out)const{
        U eq[18][2]{},rows[14]{};
        U a[2];int n=0;
        for(U h=1;h<=7&&n<2;h++)if(!par(h&c))a[n++]=h;
        assert(n==2);
        for(int i=0;i<14;i++)for(int j=0;j<3;j++){
            U v=col[V[i]][j];
            for(U t=U0[i];t;t&=t-1)for(int k=0;k<2;k++)
                if(par(a[k]&v))eq[3*countr_zero(t)+j][k]|=one(i);
        }
        for(auto&axis:eq)for(U r:axis)while(r){
            int i=lead(r);if(!rows[i]){rows[i]=r;break;}r^=rows[i];
        }
        U b=0;for(int j=0;j<14;j++)if(rows[j])b|=one(j);
        int d=0;
        for(int j=0;j<14;j++)if(!rows[j]){
            U t=one(j);
            for(U q=b;q;q&=q-1){
                U i=countr_zero(q);
                if(par(rows[i]&t))t|=one(i);
            }
            out[d++]=t;
        }
        return d;
    }
    U value(U m)const{
        U a=0;for(;m;m&=m-1)a^=V[countr_zero(m)];return a;
    }
    U usable(U c,U z,U m,U p,U q=0,U r=0)const{
        Span s;
        s.add(p);s.add(q);s.add(r);
        for(;m;m&=m-1)s.add(V[countr_zero(m)]);
        assert(s.has(plane[c][z]));
        for(U y=allowed[c];y;y&=y-1){
            U h=countr_zero(y);if(s.has(plane[h][z]))return h;
        }
        return 0;
    }
    void extend(U c,U bits){
        auto&count=counts[c];count.retainedBits++;
        extra.clear();U m=0;
        for(Point p:pending[c]){
            U z=value(p.mask&bits);
            for(U e=0;e<2;e++){
                U d=delta[c][z^(e?p.y:0)];
                if(!d)continue;
                extra.push_back({p.mask,p.x,p.y,e,d});m|=p.mask;
            }
        }
        if(!m)return;
        U orig=extra.size();
        for(U z=1;z<=7;z++)extra.push_back({0,0,plane[c][z],1,z});
        U n=extra.size();
        // Seven possible nonzero bottom inputs are the seven subsets of an independent triple.
        // Cache every singleton and pair test. No span test on a union of three masks.
        singles.resize(n);pairs.resize(n*n);
        for(U i=0;i<n;i++){
            auto &a=extra[i];
            singles[i]=usable(c,a.z,a.mask,a.y);
            for(U j=i+1;j<n;j++){
                auto &b=extra[j];
                if(a.z!=b.z)pairs[i*n+j]=usable(c,a.z^b.z,a.mask^b.mask,a.y,b.y);
            }
        }
        Words word{};
        for(int j=0;j<14;j++)word[j]=R[j]+32*(bits>>j&1);
        sort(word.begin(),word.begin()+14);
        for(U i=0;i<orig;i++)for(U j=i+1;j<n;j++){
            const auto &a=extra[i],&b=extra[j];if(a.z==b.z)continue;
            U u=a.z^b.z;
            for(U k=j+1;k<n;k++){
                const auto&t=extra[k];if(t.z==a.z||t.z==b.z||t.z==u)continue;
                count.sets++;
                U subset=0,h=0;
                if(singles[i]){subset=1;h=singles[i];}
                else if(singles[j]){subset=2;h=singles[j];}
                else if(singles[k]){subset=4;h=singles[k];}
                else if(pairs[i*n+j]){subset=3;h=pairs[i*n+j];}
                else if(pairs[i*n+k]){subset=5;h=pairs[i*n+k];}
                else if(pairs[j*n+k]){subset=6;h=pairs[j*n+k];}
                else{subset=7;h=usable(c,u^t.z,a.mask^b.mask^t.mask,a.y,b.y,t.y);}
                if(!h)continue;
                count.success++;
                Words o=word;
                int at=14;
                for(U y:{a.x+32*a.bit,b.x+32*b.bit,t.x+32*t.bit}){
                    int l=at++;while(l&&o[l-1]>y){o[l]=o[l-1];--l;}o[l]=y;
                }
                if(adjacent_find(o.begin(),o.end())==o.end())continue;
                count.collide++;
                proofs[c].try_emplace(o,Proof{chart,index,bits,a,b,t,subset,h});
            }
        }
    }
    vector<U> singles,pairs;
    // An extra test only for 479. Vanishing on the corner forces a P response.
    bool arm()const{
        for(U z=1;z<8;z++){
            Span s;
            for(U i=0;i<14;i++)if(par((V[i]>>6)&z))s.add(U0[i]);
            if(s.has(z))return true;
        }
        return false;
    }
    void run(){
        bool open=arm();
        for(U c=1;c<=3;c++){
            allowed[c]=0;
            for(U h=1;h<8;h++)if(!(h>>pv(c)&1)&&(open||(h&4)))allowed[c]|=one(h);
        }
        elems.clear();complement();collect();
        for(U c=1;c<=7;c++){
            if(!used[c]||!possible(c))continue;
            counts[c].projected++;U basis[14];int d=masks(c,basis);
            for(U i=0;i<one(d);++i){
                U b=0;for(U t=i;t;t&=t-1)b^=basis[countr_zero(t)];
                extend(c,b);
            }
        }
    }
};
template<class Engine> struct Chart{
    Engine& work;
    explicit Chart(Engine& e):work(e){}
    U code[32],coord[32],rows[30]{},ix[30]{},targets[14]{},chosen[14];
    int dim=0;
    U coordinates(U x,bool add){
        U t=0;while(x){
            int j=lead(x);
            if(!rows[j]){
                if(!add)return 0;
                rows[j]=x;ix[j]=one(dim++);t^=ix[j];break;
            }
            x^=rows[j];t^=ix[j];
        }
        return t;
    }
    void expand(U hit){
        U gauss[14];
        for(int i=0;i<14;i++)gauss[i]=targets[i]<<14;
        for(int i=0;i<14;i++){
            int k=chosen[i];
            work.U0[i]=code[k]%64;work.R[i]=code[k]/64;
            for(U v=coord[k];v;v&=v-1)gauss[countr_zero(v)]|=one(i);
        }
        for(int i=13;i>=0;i--){
            int k=i;while(k>=0&&!(gauss[k]>>i&1))k--;assert(k>=0);
            swap(gauss[k],gauss[i]);
            for(int j=0;j<14;j++)if(j!=i&&(gauss[j]>>i&1))gauss[j]^=gauss[i];
        }
        for(int i=0;i<14;i++){
            assert((gauss[i]&16383)==one(i));
            work.V[i]=gauss[i]>>14;assert(work.V[i]&&work.V[i]<512);
        }
        work.index=hit;work.run();nbase++;
    }
    using Piv=array<U,14>;
    void search(int left,int high,const Piv& piv,U selection){
        if(!left){expand(selection);return;}
        for(int i=high;i>=left-1;i--){
            U x=coord[i];
            while(x&&piv[lead(x)])x^=piv[lead(x)];
            if(x){
                Piv reduced=piv;reduced[lead(x)]=x;chosen[left-1]=i;
                search(left-1,i-1,reduced,selection|one(i));
            }
        }
    }
    void read(int id,U num,istream&f){
        assert(num>=14&&num<=32);
        for(U i=0;i<num;i++){
            assert(f>>code[i]);assert((code[i]%64)&&code[i]/64>=1&&code[i]<2048);
            if(i)assert(code[i]>code[i-1]);
            coord[i]=coordinates(tensor<6>(code[i]/64,code[i]%64),true);
        }
        assert(dim==14);
        for(U x=1;x<32;x++)for(U y=1;y<64;y++)
            assert(bool(coordinates(tensor<6>(x,y),false))==binary_search(code,code+num,64*x+y));
        // The retained outputs are (00,01,10,11,12) in that order.
        for(int col=0;col<3;col++)for(int inner=0;inner<3;inner++){
            U slice=0;
            for(int row=0;row<2;row++)if(col!=2||row==1)
                slice^=one((row*2+col)*6+3*row+inner);
            U coords=coordinates(slice,false);assert(coords);
            for(;coords;coords&=coords-1)targets[countr_zero(coords)]|=one(3*col+inner);
        }
        work.chart=id;search(14,num-1,{},0);
    }
};
#ifndef TAIL_REPLAY
static Work work;
int main(int argc,char**argv){
#ifdef __APPLE__
    assert(!pthread_set_qos_class_self_np(QOS_CLASS_BACKGROUND,0));
#endif
    assert(argc==3);
    setup();ifstream input(argv[1]);assert(input);int id,g,k=0;U n;
    while(input>>id>>g>>n){
        Chart chart{work};B before=nbase,previous=0;
        for(auto s:counts)previous+=s.collide;
        chart.read(id,n,input);B after=0;
        for(auto s:counts)after+=s.collide;
        cerr<<"chart "<<id<<" bases "<<nbase-before<<" marked "<<after-previous<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
        k++;
    }
    assert(input.eof()&&k==58&&nbase==1865292);
    ofstream witness(argv[2]);assert(witness);
    B total=0;
    for(int c=1;c<8;c++){
        Count q=counts[c];
        cerr<<"direction "<<c<<" pre "<<q.projected<<" bits "<<q.retainedBits<<" triples "<<q.sets<<" span "<<q.success<<" repeated "<<q.collide<<" unique "<<proofs[c].size()<<endl;
        vector<Words> list;
        for(auto&[o,u]:proofs[c])list.push_back(o);
        sort(list.begin(),list.end());
        for(auto&o:list){
            auto&v=proofs[c].at(o);
            cout<<c;for(auto w:o)cout<<" "<<int(w);cout<<"\n";
            witness<<total++<<" "<<c<<" "<<v.chart<<" "<<v.basis<<" "<<v.bits;
            for(auto a:{v.p,v.q,v.r})witness<<" "<<a.mask<<" "<<a.x<<" "<<a.y<<" "<<a.bit<<" "<<a.z;
            witness<<" "<<v.subset<<" "<<v.h<<"\n";
        }
    }
    witness.flush();cout.flush();assert(witness&&cout);
    cerr<<"charts "<<k<<" bases "<<nbase<<" lists "<<total<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
#endif
