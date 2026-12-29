// Independent square proof via a five-space after killing the six target slices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#ifdef NDEBUG
#error Keep all assertions
#endif
using namespace std;
using U=unsigned;
using L=uint64_t;
using Words=array<U,11>;
using Points=array<U,32>;
using Action=array<U,8>;
inline U bit(int j){return 1u<<j;}
inline U dot(U a,U b){return popcount(a&b)&1;}
inline U outer2(U a,U b){return (a&1?b:0)|(a&2?b<<2:0);}
inline U lift(U a,U b){return (a&1?b:0)|(a&2?b<<3:0);}
inline U transpose2(U w){return (w&9)|((w&2)<<1)|((w&4)>>1);}
inline U times(U w,U x){
    U z=0;
    for(int k=0;k<4;k++)if(w&bit(k))z|=x<<(6*k);
    return z;
}
// A target slice has four rows (z,0), (s,0), (0,z), (0,s), with z and s arbitrary.
inline U quotient(U m){
    return ((m>>3)&7)|((m>>6)&56)|(((m>>12)&7)<<6)|(((m>>18)&7)<<9)|
           ((((m>>15)^m)&7)<<12)|((((m>>21)^(m>>6))&7)<<15);
}
U rights[6],syndrome[16][64],owners[1<<18],howmany[1<<18];
vector<unsigned short> products[1<<18];
vector<array<U,16>> small;
vector<array<U,4096>> inner;
void init(){
    for(int j=0;j<2;j++)for(int k=0;k<3;k++){
        U target=bit(6*j+k)|bit(6*(j+2)+k+3);
        rights[j*3+k]=target;assert(quotient(target)==0);
    }
    for(U w=1;w<16;w++)for(U u=1;u<64;u++){
        U r=syndrome[w][u]=quotient(times(w,u));assert(r);
        products[r].push_back((w<<6)|u);owners[r]|=bit(w);howmany[r]++;
    }
    for(U a=1;a<4;a++)for(U b=1;b<4;b++)if(a!=b)
        for(U c=1;c<4;c++)for(U d=1;d<4;d++)if(c!=d)for(int trans=0;trans<2;trans++){
            array<U,16> m{};
            U x[2]={a,b},y[2]={c,d};
            for(U i=0;i<16;i++){
                U w=trans?transpose2(i):i;
                for(U j=0;j<4;j++)if(w&bit(j))m[i]^=outer2(x[j/2],y[j%2]);
            }
            small.push_back(m);
        }
    vector<Action> g;
    for(U i=7;i;i--)for(U j=7;j;j--)for(U k=7;k;k--){
        Action a{0,i,j,i^j,k,i^k,j^k,i^j^k};
        if(set<U>(a.begin(),a.end()).size()==8)g.push_back(a);
    }
    for(auto& a:g)for(auto& b:g){
        bool good=true;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(dot(a[bit(i)],b[bit(j)])!=U(i==j))good=false;
        if(!good)continue;
        auto& p=inner.emplace_back();
        for(U u=0;u<64;u++)for(U v=0;v<64;v++)
            p[u*64+v]=64*(a[u&7]+8*a[u>>3])+b[v&7]+8*b[v>>3];
    }
    assert(inner.size()==168&&small.size()==72);
}
set<Words> questions,got;
L counts=0,passes=0;
void lists(int w,int left,Words row){
    if(!left){
        ++counts;
        for(U y=1;y<16;y++){
            int n=0;for(U x:row)n+=dot(x,y);
            int k=(y&3)&&(y>>2)&&((y&3)!=(y>>2))?6:3;
            if(n<k)return;
        }
        passes++;
        Words rep=row;
        for(auto& op:small){
            Words z=row;for(auto& c:z)c=op[c];sort(z.begin(),z.end());
            if(z<rep)rep=z;
        }
        questions.insert(rep);return;
    }
    if(w==16)return;
    for(int take=0;take<=left;take++){
        fill_n(row.end()-left,take,w);
        lists(w+1,left-take,row);
    }
}
struct Tagged{
    U table[24]{},which[24]{},rank=0;
    bool insert(U x,U t){
        while(x){
            int j=int(bit_width(x)-1);
            if(!table[j]){table[j]=x;which[j]=t;rank++;return true;}
            x^=table[j];t^=which[j];
        }
        return false;
    }
    U express(U x)const{
        U m=0;
        while(x){
            int j=int(bit_width(x)-1);assert(table[j]);x^=table[j];m^=which[j];
        }
        return m;
    }
};
struct Quotient{
    Points v{};
    int size=1;
    bool increase(U x){
        for(int j=0;j<size;j++)if(x==v[j])return false;
        assert(size<=16);
        for(int j=0;j<size;j++)v[j+size]=v[j]^x;
        size*=2;return true;
    }
};
struct Search{
    L presentations=0,full=0,candidates=0,bases=0,normal=0;
    Words list{},selected{};
    vector<int> hits;
    U alph=0,other=0,need=0;
    vector<U> rest;
    int m=0;
    bool reverse=false;
    set<Points> cleared;
    set<Words> tried;
    void record(const Tagged& t){
        ++bases;
        Words f{};
        for(int i=0;i<11;i++)f[i]=(list[i]<<12)|(selected[i]<<6);
        for(int j=0;j<6;j++)for(U v=t.express(rights[j]);v;v&=v-1)f[countr_zero(v)]|=bit(j);
        for(auto& p:f){
            U w=p>>12,u=(p>>6)&63,v=p&63;
            assert(w&&u&&v);
            if(reverse)p=(transpose2(w)<<12)|(v<<6)|u;
        }
        sort(f.begin(),f.end());if(!tried.insert(f).second)return;
        Words best=f;
        for(auto& g:inner){
            Words y=f;
            for(auto& p:y)p=(p&~4095u)|g[p&4095];
            sort(y.begin(),y.end());
            if(y<best)best=y;
        }
        if(got.insert(best).second)normal++;
    }
    void basis(int i,const vector<U> boxes[16],const Tagged& t){
        if(i==11){record(t);return;}
        U first=i&&list[i-1]==list[i]?selected[i-1]+1:1;
        for(U x:boxes[list[i]])if(x>=first){
            auto b=t;if(!b.insert(times(list[i],x),bit(i)))continue;
            selected[i]=x;basis(i+1,boxes,b);
        }
    }
    void check(Points t){
        ++full;U covered=0,n=0;
        for(auto y:t){covered|=owners[y];n+=howmany[y];}
        if(n<11||(covered&need)!=need)return;
        sort(t.begin(),t.end());if(!cleared.insert(t).second)return;
        vector<U> boxes[16];
        for(U y:t)for(U z:products[y])boxes[z>>6].push_back(z&63);
        for(int i=0;i<11;i++){
            int k=i;while(i<10&&list[i+1]==list[i])i++;
            if(int(boxes[list[i]].size())<i-k+1)return;
        }
        candidates++;
        for(auto& values:boxes)sort(values.begin(),values.end());
        basis(0,boxes,{});
    }
    void finish(Quotient q){
        // Each hit-group assignment needs at most two further independent outside point images.
        ++presentations;
        if(q.size==32){check(q.v);return;}
        assert(q.size==8||q.size==16);
        for(size_t i=0;i<rest.size();i++){
            U a=rest[i];auto t=q;
            if(!t.increase(a))continue;
            if(t.size==32)check(t.v);
            else for(size_t j=i+1;j<rest.size();j++){
                auto u=t;
                if(u.increase(rest[j]))check(u.v);
            }
        }
    }
    void orient(Words input,bool flip,U a,U b){
        reverse=flip;
        if(flip)for(auto& v:input)v=transpose2(v);
        sort(input.begin(),input.end());list=input;
        U f=outer2(a,b);
        alph=a;other=(a==1?2:1);need=0;
        rest.clear();hits.clear();cleared.clear();
        for(int i=0;i<11;i++){
            U w=list[i];need|=bit(w);
            if(dot(f,w))hits.push_back(i);
            else for(int j=1;j<64;j++)rest.push_back(syndrome[w][j]);
        }
        sort(rest.begin(),rest.end());rest.erase(unique(rest.begin(),rest.end()),rest.end());
        m=int(hits.size());assert(m>=3&&m<=5);
        // Choose three independent projected first-row components and send them to the units.
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            int p[5]{};p[i]=1;p[j]=2;p[k]=4;
            int choices=1;
            for(int l=0;l<m;l++)if(!p[l]){p[l]=-choices;choices*=8;}
            int extra=m==5?218:1; // zero, or one of 7 nonzero directions with a nonempty five-bit support
            for(int code=0;code<choices;code++)for(int z=0;z<extra;z++){
                U line=z?1+(z-1)/31:0,mask=z?1+(z-1)%31:0;
                Tagged t{};Quotient q;bool ok=true;
                for(int h=0;h<m;h++){
                    U w=list[hits[h]],x=p[h]>0?U(p[h]):U((code/(-p[h]))%8);
                    U u=lift(alph,x)^lift(other,mask&bit(h)?line:0);
                    if(!u||!t.insert(times(w,u),0)){ok=false;break;}
                    q.increase(syndrome[w][u]);
                }
                if(ok)finish(q);
            }
        }
    }
    void run(const Words& y){
        U a=1,b=1;int least=12;
        for(U i=1;i<4;i++)for(U j=1;j<4;j++){
            int n=0;for(U w:y)n+=dot(w,outer2(i,j));
            if(n<least){least=n;a=i;b=j;}
        }
        assert(least>=3&&least<=5);
        orient(y,false,a,b);orient(y,true,b,a);
    }
};
int main(int argc,char**argv){
    assert(argc==2);init();lists(1,11,{});
    cout<<"counts "<<counts<<" viable "<<passes<<" questions "<<questions.size()<<endl;
    int i=0;L examined=0,usable=0,total=0,assignments=0;
    for(auto& q:questions){
        Search study;study.run(q);examined+=study.full;usable+=study.candidates;total+=study.bases;assignments+=study.presentations;
        if(++i%50==0||study.normal)cerr<<i<<" full "<<study.full<<" passed "<<study.candidates<<" bases "<<study.bases<<" new "<<study.normal<<" cumulative "<<got.size()<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout<<"assignments "<<assignments<<" spaces tested "<<examined<<" passing "<<usable<<" bases "<<total<<" solutions "<<got.size()<<endl;
    ifstream input(string(argv[1])+"/square.tsv");assert(input);
    set<Words> cases,results;
    for(string line;getline(input,line);){
        istringstream f(line);char c;assert(f>>c);
        int id;if(c=='C')assert(f>>id);else assert(c=='F');
        Words w;for(auto& z:w)assert(f>>z);
        if(c=='C')assert(cases.insert(w).second);else assert(results.insert(w).second);
    }
    cout<<"primary cases "<<cases.size()<<" solutions "<<results.size()<<endl;
    assert(input.eof()&&cases==questions&&got==results);
}
