// Independent reconstruction of every terminal correction. No include of the primary kernel.
// Probe the opposite (B) side on two disjoint three-spaces. Solve paired 18-bit subset sums.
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
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using U=unsigned;
using G=uint64_t;
using Row=uint16_t;
using Mat=array<Row,9>;
using Output=array<Row,23>;
using Triple=array<Row,3>;
static inline U one(int j){return 1u<<j;}
static inline U lsb(U x){return x&-x;}
static inline int idx(U x){assert(x);return countr_zero(x);}
static inline U dot(U a,U b){return popcount(a&b)&1;}
static inline void change(Mat& m,U a,U b){for(;b;b-=lsb(b))m[idx(b)]^=a;}
static int rank2(const Mat& z){
    U a=0,b=0;
    for(U y:z){
        if(!y||y==a||y==b||y==(a^b))continue;
        if(!a)a=y;else if(!b)b=y;else return 3;
    }
    return int(a!=0)+int(b!=0);
}
static Mat slice(U h){
    Mat m{};
    for(int j=0;j<9;j++)for(int i=0;i<9;i++)
        if(i%3==j/3&&((h>>(3*(i/3)+j%3))&1))m[j]|=one(i);
    return m;
}
static inline U applyB(const Mat& m,U b){
    U a=0;while(b){a^=m[idx(b)];b-=lsb(b);}
    return a;
}
static int dimension(U s){
    U q=1;int d=0;
    for(;s;s-=lsb(s)){
        U a=idx(s);
        if(q&one(a))continue;
        d++;
        for(U r=q;r;r-=lsb(r))q|=one(a^idx(r));
    }
    return d;
}
struct Subsets{
    U at[18]{},tag[18],relations[19];
    int dep=0;
    inline void add(U z,U label){
        while(z){
            int i=idx(z);
            if(!at[i]){at[i]=z;tag[i]=label;return;}
            z^=at[i];label^=tag[i];
        }
        relations[dep++]=label;
    }
    template<class F> void each(U y,F f)const{
        U mask=0;
        while(y){
            int i=idx(y);if(!at[i])return;
            y^=at[i];mask^=tag[i];
        }
        f(mask);
        for(U t=1;t<one(dep);t++){mask^=relations[idx(t)];f(mask);}
    }
};
static U probes[2][8];
static void initialize(){
    constexpr U B[2][3]={{0x12b,0x05d,0x0e6},{0x0b8,0x1c1,0x0f1}};
    for(int i=0;i<2;i++)for(U j=1;j<8;j++)probes[i][j]=probes[i][j^lsb(j)]^B[i][idx(j)];
    set<U> z;
    for(U a:probes[0])for(U b:probes[1])assert(z.insert(a^b).second);
}
struct Restoration{
    int id,n,d;
    U sel[8]{},inside[8]{},linear[8][512]{},missing[8]{};
    Mat targets[8]{};
    G rows=0,active=0,frames=0,requests=0,hits[3]{},counts[4]{},eligible[4]{},second=0;
    Triple slot[19]{};
    Subsets cells[7][7];
    U live;int mode,key;
    G more=0,additional=0,feasible=0,extraLow[3]{};
    bool unfiltered=false;
    set<Output> unseen;
    vector<array<U,2>> deficient;
    set<Output> lists[4];
    map<pair<int,Output>,G> joins;
    explicit Restoration(const string& orig,int type):id(type){
        ifstream h(orig);assert(h);
        string line;
        for(int i=0;i<=type;i++)assert(getline(h,line));
        istringstream f(line);int k,cap;
        assert(f>>k>>cap>>d&&k==type&&(d==2||d==3));n=23-2*d;
        for(int i=0;i<d;i++){
            U p;assert(f>>p&&p&&p<512);
            for(U j=0;j<one(i);j++)inside[one(i)+j]=inside[j]^p;
        }
        for(U a=511;a;a--){
            U y=0;for(int i=0;i<d;i++)y+=dot(inside[one(i)],a)<<i;
            sel[y]=a;
        }
        for(U i=1;i<one(d);i++){
            assert(sel[i]);targets[i]=slice(sel[i]);
            for(U x=0;x<512;x++)linear[i][x]=dot(x,sel[i]);
            if(d==2)for(U x=1;x<4;x++)if(!dot(i,x))missing[i]=inside[x];
        }
    }
    inline Mat residual(const Mat& target,U mask)const{
        Mat n=target;
        for(U t=mask;t;t-=lsb(t)){
            auto [x,y,w]=slot[idx(t)];
            for(U b=y;b;b-=lsb(b))n[idx(b)]^=x;
        }
        return n;
    }
    void prepare(){
        U a[2][7][19];
        for(int j=0;j<2;j++)for(int i=0;i<7;i++)for(int t=0;t<n;t++)
            a[j][i][t]=dot(probes[j][i+1],slot[t][1])?slot[t][0]<<(9*j):0;
        for(int i=0;i<7;i++)for(int j=0;j<7;j++){
            Subsets& s=cells[i][j];fill_n(s.at,18,0);s.dep=0;
            for(int k=n-1;k>=0;k--)s.add(a[0][i][k]|a[1][j][k],one(k));
        }
    }
    vector<U> solve(const Mat& target,bool first){
        if(first||mode!=2)requests++;
        U l[7],r[7];
        for(int j=0;j<7;j++){
            l[j]=applyB(target,probes[0][j+1]);
            r[j]=applyB(target,probes[1][j+1])<<9;
        }
        vector<U> ok;
        for(int i=0;i<7;i++)for(int j=0;j<7;j++){
            cells[i][j].each(l[i]|r[j],[&](U mask){
                if(rank2(residual(target,mask))<3)ok.push_back(mask);
            });
        }
        sort(ok.begin(),ok.end());ok.erase(unique(ok.begin(),ok.end()),ok.end());
        if(first)for(U m:ok){
            int h=rank2(residual(target,m));hits[h]++;
            if(d==3&&h<2){
                U k=1;while(k<8&&targets[k]!=target)k++;
                assert(k<8);deficient.push_back({k,m});
            }
            if(d==2&&h!=2){
                cerr<<"low response at "<<id<<" "<<key<<" rank "<<h<<endl;exit(3);
            }
        }
        if(d==3)erase_if(ok,[&](U x){return rank2(residual(target,x))!=2;});
        return ok;
    }
    void join(int which,const array<U,3>& f,const array<U,3>& mask){
        const bool extra=which==1&&mode==2;
        if(extra)additional++;else counts[which]++;
        U dual[8]{};
        for(U x=1;x<one(d);x++){
            U t=0;for(int j=0;j<d;j++)t+=dot(x,f[j])<<j;
            assert(t&&!dual[t]);dual[t]=inside[x];
        }
        Output w;
        for(int i=0;i<n;i++){
            U t=0;
            for(int j=0;j<d;j++)t+=(linear[f[j]][slot[i][2]]^((mask[j]>>i)&1))<<j;
            w[i]=slot[i][2]^dual[t];assert(w[i]);
        }
        for(int j=0;j<d;j++)w[n+2*j]=w[n+2*j+1]=dual[one(j)];
        // The singleton pair has f bits 1,1, its second member also has g bit 1.
        if(which==1)w[n]^=dual[2];
        sort(w.begin(),w.end());
        int size=1;
        for(int h=1;h<23;h++)size+=w[h-1]!=w[h];
        if(which!=3&&size!=23-which)return;
        if(extra){feasible++;unseen.insert(w);return;}
        eligible[which]++;
        lists[which].insert(w);
        if(which>=2)joins[{int(rows-1),w}]++;
    }
    void triangles(U f,const vector<U>& masks){
        U g=f==3?2:3; // other complementary functional than the primary in each case
        for(U m:masks){
            Mat A=residual(targets[f],m);
            set<U> span{0};
            for(U x:A)if(x&&!span.count(x)){
                auto z=span;for(auto y:z)span.insert(y^x);
            }
            Mat T{};
            for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(A[i]&one(j))T[j]|=one(i);
            set<U> right{0};
            for(U y:T)if(y&&!right.count(y)){
                auto z=right;for(auto x:z)right.insert(x^y);
            }
            assert(span.size()==4&&right.size()==4);
            int num=0;
            for(U x:span)for(U y:right)if(x&&y){
                Mat b=A;change(b,x,y);if(rank2(b)!=1)continue;
                auto goal=targets[g];change(goal,x,y);
                num++;
                if(mode==2)more++;else second++;
                for(U k:solve(goal,false)){
                    if(mode==2)extraLow[rank2(residual(goal,k))]++;
                    join(1,{f,g,0},{m,k,0});
                }
            }
            assert(num==6);
        }
    }
    void frame(){
        frames++;prepare();deficient.clear();
        vector<U> sets[8];U can=0;
        for(U h=1;h<one(d);h++){
            sets[h]=solve(targets[h],true);
            if(sets[h].empty())continue;
            assert(live&one(h));can|=one(h);
            if(d==2&&(unfiltered||mode==3))triangles(h,sets[h]);
        }
        if(!deficient.empty()){
            // Save the actual low-rank hits even though the three-double join uses only rank two.
            for(auto [k,m]:deficient){
                cerr<<id<<" "<<key<<" "<<rows-1<<" "<<frames-1<<" "<<k<<" "<<sel[k]<<" "<<m<<" "<<can;
                for(int i=0;i<n;i++)for(auto x:slot[i])cerr<<" "<<x;
                cerr<<endl;
            }
        }
        for(U i=1;i<one(d);i++)for(U j=i+1;j<one(d);j++)if(can&one(i)&&can&one(j)){
            if(d==2){
                for(auto a:sets[i])for(auto b:sets[j])join(2,{i,j,0},{a,b,0});
            }else{
                for(U h=j+1;h<8;h++)if((i^j^h)&&(can&one(h)))
                    for(auto a:sets[i])for(auto b:sets[j])for(auto c:sets[h])join(3,{i,j,h},{a,b,c});
            }
        }
    }
    void restore(int i){
        if(i==n){frame();return;}
        if(i+1==n||slot[i][2]!=slot[i+1][2]){restore(i+1);return;}
        auto a=slot[i],b=slot[i+1];
        assert(i+2==n||a[2]!=slot[i+2][2]);assert(a[0]!=b[0]&&a[1]!=b[1]);
        restore(i+2);
        slot[i][1]=a[1]^b[1];slot[i+1][0]=a[0]^b[0];
        restore(i+2);
        slot[i]=a;slot[i+1]=b;
        slot[i][0]=a[0]^b[0];slot[i+1][1]=a[1]^b[1];
        restore(i+2);
        slot[i]=a;slot[i+1]=b;
    }
    void process(const string& path,const vector<int>& modes){
        ifstream in(path);assert(in);string line;
        while(getline(in,line)){
            istringstream f(line);int type;assert(f>>type>>key>>live&&type==id&&key>=0&&live);
            if(d==2)mode=modes.at(key);else mode=0;
            for(int j=0;j<n;j++)for(auto& x:slot[j])assert(f>>x&&x&&x<512);
            f>>ws;assert(f.eof());rows++;
            if(d==3&&dimension(live)<3)continue;
            active++;restore(0);
        }
        assert(in.eof());
    }
    void fullLists(const string& path)const{
        assert(unfiltered&&d==2&&second+more==6*hits[2]&&hits[0]==0&&hits[1]==0);
        assert(extraLow[0]+extraLow[1]+extraLow[2]==additional);
        set<Output> every=unseen;
        every.insert(lists[1].begin(),lists[1].end());
        ofstream out(path);assert(out);
        out<<id<<" "<<more<<" "<<additional<<" "<<feasible<<" "<<unseen.size()<<" "<<every.size();
        for(G x:extraLow)out<<" "<<x;
        out<<char(10);
        for(auto& w:every){
            for(int j=0;j<23;j++)out<<(j?" ":"")<<w[j];
            out<<char(10);
        }
        out.close();assert(out);
    }
    void report()const{
        cout<<id<<" "<<rows<<" "<<active<<" "<<frames<<" "<<requests<<" "<<hits[0]<<" "<<hits[1]<<" "<<hits[2]<<" "<<second;
        for(int j=1;j<=3;j++)cout<<" "<<counts[j]<<" "<<eligible[j]<<" "<<lists[j].size();
        cout<<endl;
    }
};
static Output outputWords(istringstream& f){
    Output w;
    for(U i=0;i<23;i++){
        U a,b;assert(f>>a>>b>>w[i]&&a&&b&&w[i]);
    }
    f>>ws;assert(f.eof());sort(w.begin(),w.end());return w;
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);initialize();string dir=argv[1],label=argv[2],role=argv[3];
    Restoration test(dir+"/original.tsv",stoi(label));
    string line;
    if(test.d==2){
        test.unfiltered=argc==5;
        string block=dir+"/blocks/"+role;
        ifstream inputs(block+"/front.tsv");assert(inputs);
        vector<int> modes;int type,mode,route;
        while(getline(inputs,line)){
            istringstream f(line);assert(f>>type>>mode>>route&&type==test.id&&(mode==2||mode==3));
            modes.push_back(mode);
        }
        assert(inputs.eof()&&!modes.empty());
        test.process(block+"/n.tsv",modes);
        set<Output> reference[3];
        ifstream records(block+"/w.tsv");assert(records);
        while(getline(records,line)){
            istringstream f(line);int x;assert(f>>x>>type&&type==test.id&&(x==1||x==2));
            for(int j=0,k;j<7;j++)assert(f>>k);
            Output w;for(auto& a:w)assert(f>>a&&a);
            f>>ws;assert(f.eof()&&reference[x].insert(w).second);
        }
        test.report();
        assert(records.eof()&&reference[1]==test.lists[1]&&reference[2]==test.lists[2]);
        if(test.unfiltered)test.fullLists(argv[4]);
        ifstream joined(block+"/two.tsv");assert(joined);G raw=0;
        map<pair<int,Output>,G> want;
        while(getline(joined,line)){
            istringstream f(line);G seq;int key;assert(f>>seq>>key&&seq==raw++);
            auto w=outputWords(f);
            int n=1;for(int j=1;j<23;j++)n+=w[j]!=w[j-1];
            if(n==21)want[{key,w}]++;
        }
        assert(joined.eof()&&raw==test.counts[2]&&want==test.joins);
    }else{
        bool core=test.id==411||test.id==413;
        string f=core?dir+"/core":dir;
        test.process(f+"/"+role+".tsv",{});
        ifstream file(core?f+"/h"+label+".tsv":f+"/three.tsv");assert(file);
        map<pair<int,Output>,G> want;
        while(getline(file,line)){
            istringstream row(line);int idx;
            if(core){
                int j;assert(row>>j>>idx);
            }else{
                int h,k,j;assert(row>>h>>idx>>k>>j&&h==432);
                if(test.id!=432)continue;
            }
            auto w=outputWords(row);
            want[{idx,w}]++;
        }
        if(!core)for(auto&[k,n]:want){assert(!(n%27));n/=27;}
        test.report();
        assert(file.eof()&&want==test.joins);
    }
}
