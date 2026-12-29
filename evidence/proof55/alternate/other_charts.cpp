// Independent bridge. Check both orientations of the square, every bit of the
// eleven lifts, all elementary subsets, and chart coverage by a generator closure.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#ifdef NDEBUG
#error Assertions on
#endif
using namespace std;
using U=unsigned;
using L=uint64_t;
using Basis=array<U,14>;
using Word=array<U,11>;
using Point=uint16_t;
using List=vector<Point>;
using Map=array<Point,2048>;
inline U bit(int j){return 1u<<j;}
inline U first(U x){return countr_zero(x);}
inline U dot(U a,U b){return popcount(a&b)&1;}
inline U product(U w,U u){
    U t=0;for(;w;w&=w-1)t|=u<<(6*first(w));return t;
}
inline Point point(U x){
    assert(x);U y=0,w=0;
    for(U j=0;x;x>>=6,j++){
        U v=x&63;if(!v)continue;
        if(y&&y!=v)return 0;
        w|=bit(j);y=v;
    }
    return Point(w*64+y);
}
struct Span{
    U parent[30]{},via[30]{},piv=0;
    void add(U x,U t=0){
        while(x&piv){int j=bit_width(x&piv)-1;x^=parent[j];t^=via[j];}
        if(!x)return;
        int h=bit_width(x)-1;
        for(U s=piv;s;s&=s-1){
            int i=first(s);if(parent[i]&bit(h)){parent[i]^=x;via[i]^=t;}
        }
        parent[h]=x;via[h]=t;piv|=bit(h);
    }
    U coordinates(U x)const{
        U t=0;while(x){
            int i=first(x&piv);assert(i<30);t^=via[i];x^=parent[i];
        }
        return t;
    }
    int dim()const{return popcount(piv);}
    Basis identity()const{
        Basis v{};int j=0;assert(dim()==14);
        for(U y:parent)if(y)v[j++]=y;
        return v;
    }
};
List elementary(const Basis& v){
    // Read every nonzero vector by binary subset expansion and factor if elementary.
    List give;U values[16384]{};for(U i=1;i<16384;i++){
        U x=values[i]=values[i&(i-1)]^v[first(i)];assert(x);
        Point p=point(x);if(p)give.push_back(p);
    }
    sort(give.begin(),give.end());return give;
}
inline U transpose(U w){return (w&9)|((w&2)<<1)|((w&4)>>1);}
inline U multiline(U a,U b){return (a&1?b:0)|(a&2?b<<2:0);}
array<U,2> pure(U x){
    for(U i=1;i<4;i++)for(U j=1;j<4;j++)if(multiline(i,j)==x)return {i,j};
    return {};
}
set<vector<U>> result;
void support(const Word& w,const Word& u,U idx,U chart,U side){
    U arr[2048]{};
    for(U i=1;i<2048;i++){
        int k=first(i);
        U y=arr[i]=arr[i&(i-1)]^product(w[k],u[k]);
        assert(y);U a=point(y);if(!a||has_single_bit(i))continue;
        U w1=a>>6,u1=a&63;
        Span R,V;vector<U> q,z;
        for(U j=0;j<11;j++)if(i&bit(j)){R.add(w[j]);V.add(u[j]);q.push_back(w[j]);z.push_back(u[j]);}
        R.add(w1);V.add(u1);q.push_back(w1);z.push_back(u1);
        if(int(q.size())-V.dim()<3)continue;
        assert(q.size()==8&&R.dim()==4&&V.dim()==4&&set<U>(q.begin(),q.end()).size()==8);
        set<U> aa,bb;vector<U> rest;
        for(auto x:q){auto [l,r]=pure(x);if(l){aa.insert(l);bb.insert(r);}else rest.push_back(x);}
        assert(aa.size()*bb.size()==6&&rest.size()==2&&pure(rest[0]^rest[1])[0]);
        vector<U> line{idx,chart,side,i,w1,u1};line.insert(line.end(),q.begin(),q.end());line.insert(line.end(),z.begin(),z.end());
        assert(result.insert(line).second);
    }
}
using Double=array<U,2>;
U contravariant(U u,Double t){
    U x=0;
    for(int j=0;j<3;j++){
        U y=0;for(U i=0;i<4;i++)if(dot(i,t[0])==dot(u,bit(j))&&dot(i,t[1])==dot(u,bit(j+3)))y=i;
        x|=((y&1)+4*(y&2))<<j;
    }
    return x;
}
map<Basis,U> spaces;
L starts=0,raw=0,trimmed=0;
using Source=array<int,7>;
map<Basis,set<Source>> paths;
set<Basis> shortFrames;
U target(int j){
    return (j<6?bit(6*(j/3)+j%3):0)|bit(6*(2+j/3)+j%3+3);
}
void lift(Word w,Word x,Word y,Double a,Double b,int id,int flip){
    ++starts;Word packed{},part{},v{};U invisible=0;
    Span e;
    for(int i=0;i<11;i++){
        U u=contravariant(x[i],a);x[i]=u;
        U r=0;for(int j=0;j<4;j++)if(w[i]&bit(j))r^=multiline(a[j/2],b[j%2]);
        packed[i]=product(r,u);e.add(packed[i],bit(i));
        if(!(u&7))invisible|=bit(i);
    }
    assert(e.dim()==11);
    for(U j=0;j<6;j++){
        U m=e.coordinates(target(j));for(;m;m&=m-1)v[first(m)]|=bit(j);
    }
    for(int j=0;j<11;j++){
        assert(v[j]==contravariant(y[j],b));part[j]=product(x[j]&7,v[j]);
    }
    U coeff[2048]{};
    for(U z=0;z<2048;z++){
        if(z)coeff[z]=coeff[z&(z-1)]^part[first(z)];
        if(coeff[z])continue;
        ++raw;if(z&invisible)continue;
        ++trimmed;Span h;
        for(int j=0;j<11;j++)h.add(packed[j]|((z&bit(j))?(x[j]<<24):0));
        for(int k=6;k<9;k++)h.add(target(k));
        for(int k=0;k<9;k++)h.coordinates(target(k));
        auto key=h.identity();
        spaces[key]++;
        Source e{id,flip,int(a[0]),int(a[1]),int(b[0]),int(b[1]),int(z)};
        assert(paths[key].insert(e).second);
        if(b==Double{1,2}&&(a==Double{1,2}||a==Double{2,1}||a==Double{3,2}))shortFrames.insert(key);
    }
}
void squares(string dir){
    vector<Double> group;
    for(U x=1;x<4;x++)for(U y=1;y<4;y++)if(x!=y)group.push_back({x,y});
    map<Word,int> index;
    ifstream s(dir+"/square.tsv");assert(s);
    U idx=0;
    for(string line;getline(s,line);){
        char c;istringstream r(line);assert(r>>c);
        Word w,u,v;
        if(c=='C'){
            int i;assert(r>>i);
            for(auto& z:w)assert(r>>z);
            assert(index.emplace(w,i).second);
        }else{
            assert(c=='F');
            for(int j=0;j<11;j++){U e;assert(r>>e);w[j]=e>>12;u[j]=(e>>6)&63;v[j]=e&63;}
            support(w,u,idx,index.at(w),0);support(w,v,idx,index.at(w),1);
            for(int k=0;k<2;k++){
                for(auto a:group)for(auto b:group)lift(w,u,v,a,b,idx,k);
                swap(u,v);for(auto& x:w)x=transpose(x);
            }
            ++idx;
        }
    }
    cout<<"square "<<idx<<" eligible "<<result.size()<<" transforms "<<starts<<" unrestricted "<<raw
        <<" distinct masks "<<trimmed<<" spaces "<<spaces.size()<<endl;
    assert(s.eof()&&idx==504&&result.size()==27&&starts==36288&&spaces.size()==10008);
    ifstream p(dir+"/paired.tsv");assert(p);
    for(string line;getline(p,line);){
        istringstream f(line);vector<U> r;U x;
        while(f>>x)r.push_back(x);
        assert(f.eof()&&result.erase(r));
    }
    assert(p.eof()&&result.empty());
}
void compare(string dir){
    vector<Map> generators;
    // Row/column bases and inner action, using six elementary generators.
    for(int k=0;k<6;k++){
        auto& g=generators.emplace_back();
        for(U w=1;w<32;w++)for(U q=1;q<64;q++){
            U a=w&3,b=w>>2,v=q&7,y=q>>3;
            auto move=[&](U x){
                if(k==0)return ((x&1)<<2)|(x>>1);
                if(k==1)return x^((x&2)>>1);
                if(k==2)return (x&4)|((x&2)>>1)|((x&1)<<1);
                if(k==3)return x^((x&2)>>1);
                return x^((x&2)<<1);
            };
            if(k<2){v=move(v);y=move(y);}
            else if(k<5){a=move(a)&3;b=move(b);}
            else{a^=b&3;y^=v;}
            g[(w<<6)|q]=Point((a+4*b)*64+v+8*y);
        }
    }
    map<List,int> requested;
    for(auto& [h,n]:spaces)assert(requested.emplace(elementary(h),-1).second);
    map<int,int> totals;int rows=0;vector<List> roots;
    ifstream c(dir+"/skip14.tsv");assert(c);
    set<List> orbits;
    for(string line;getline(c,line);){
        istringstream f(line);int id,st,n;assert(f>>id>>st>>n&&id==rows++&&n>=14&&st>0);
        List root(n);Span e;
        for(auto& x:root){assert(f>>x&&x>64&&x<2048);e.add(product(x>>6,x&63));}
        assert(elementary(e.identity())==root&&requested.contains(root));
        roots.push_back(root);set<List> found={root};vector<List> todo={root};
        for(size_t j=0;j<todo.size();j++){
            auto q=todo[j];
            if(auto v=requested.find(q);v!=requested.end()){
                assert(v->second==-1);v->second=id;totals[id]++;
            }
            for(auto& g:generators){
                List next=q;
                for(auto& x:next)x=g[x];
                sort(next.begin(),next.end());
                if(found.insert(next).second)todo.push_back(next);
            }
        }
        assert(orbits.insert(*found.begin()).second&&st*found.size()==8064);
    }
    assert(c.eof()&&orbits.size()==58&&totals.size()==58);
    int least=20000,n=0;
    for(auto& [id,sz]:totals){assert(sz);least=min(least,sz);n+=sz;}
    assert(n==10008);
    cout<<"individual chart orbits "<<orbits.size()<<" claimed starts covered "<<n<<" smallest part "<<least<<endl;
    // Match the primary incidence witness rows in a different coordinate normal form.
    ifstream data(dir+"/chart-witness.tsv");assert(data);
    for(string line;getline(data,line);){
        int info[21];istringstream f(line);for(int& x:info)assert(f>>x);
        Span e;for(int i=0;i<14;i++){U x;assert(f>>x&&x<bit(30));e.add(x);}
        f>>ws;assert(f.eof());auto k=e.identity();
        auto pts=elementary(k);
        assert(spaces.at(k)==U(info[19])&&requested.at(pts)==info[0]);
        Source arg{};copy_n(info+12,7,arg.begin());
        assert(paths.at(k).contains(arg)&&int(shortFrames.contains(k))==info[20]);
        // The axes must really belong to the chart group, with one common shear.
        bool shear=info[1]>7;
        bool distinct[8]{};
        for(int j=0;j<8;j++){
            int x=0;
            for(int i=0;i<3;i++)if(j&(1<<i))x^=info[4+i];
            assert((x&7)==0&&x>=0&&x<64&&!distinct[x>>3]);distinct[x>>3]=true;
        }
        for(int i=0;i<3;i++){
            int image=info[4+i];
            assert(info[1+i]==(image>>3)+(shear?image:0));
        }
        assert(info[11]==16&&info[7]!=info[8]);
        for(int j=0;j<2;j++){
            int v=info[7+j],b=info[9+j];
            assert(v>0&&v<4&&b>0&&b<32&&((b>>2)&3)==v&&(b&3)==(shear?v:0));
        }
        List moved;
        for(U x:roots.at(info[0])){
            U z=0,w=0;
            for(int j=0;j<6;j++)if(x&bit(j))z^=info[1+j];
            for(int j=0;j<5;j++)if(x&bit(6+j))w^=info[7+j];
            moved.push_back(Point(w*64+z));
        }
        sort(moved.begin(),moved.end());assert(pts==moved);
        assert(spaces.erase(k));
    }
    assert(data.eof()&&spaces.empty());
    cout<<"All "<<paths.size()<<" space, source, flag, frequency and chart actions verified."<<endl;
}
int main(int argc,char**argv){assert(argc==2);squares(argv[1]);compare(argv[1]);}
