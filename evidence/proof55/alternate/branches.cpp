// Reconstruct the 14+3 interface from the reverse-search tree. No score, no preferred basis.
#include "tree.hpp"
using namespace pivots;
using namespace std;
using Bundle=array<uint8_t,18>; // c, followed by 17 six-bit labels
struct Hash{
    size_t operator()(const Bundle& w)const{
        L x=0;for(auto a:w)x=x*71+a;return size_t(x);
    }
};
struct Pick{U word,value,support,delta;};
struct Elementary{U r,v,mask;};
struct Labor{
    L bases=0,arms=0,rank1=0,seeds=0,points=0,queries=0,tried=0,kept=0;
};
static U F[8][8],D[8][512],bottom[8][512],four[32][32],eligible[8][2];
static void setup(){
    for(U c=1;c<8;c++){
        U ortho[3],m=0;
        for(U i=1;i<=7;i++)if(!par(i,c))ortho[m++]=i;
        assert(m==3);
        for(U z=1;z<=7;z++){
            F[c][z]=rectangle<3>(c,z);D[c][F[c][z]]=z;
            if(z>(z^c))continue;
            eligible[c][1]|=bit(z);
            if((c&4)||(z&4))eligible[c][0]|=bit(z);
        }
        assert(popcount(eligible[c][1])==3);
        for(U v=1;v<512;v++){
            U y=0;
            for(int j=0;j<2;j++)for(U i=ortho[j];i;i-=first(i))y^=((v>>(3*lo(i)))&7)<<(3*j);
            bottom[c][v]=y;
            assert((y==0)==bool(D[c][v]));
        }
    }
    for(U w=1;w<=31;w++)for(U u=0;u<=31;u++){
        U v=min(u,u^w);
        int l=int(bit_width(w)-1);assert(!(v&bit(l)));
        four[w][u]=(v&(bit(l)-1))|((v>>(l+1))<<l);
    }
}
struct Scan{
    Labor totals;
    unordered_set<Bundle,Hash> answers;
    vector<Elementary> points;
    vector<Pick> options;
    vector<U> seeds;
    ofstream p;
    Labels b;
    U possible[8][8];
    explicit Scan(string outfile):p(outfile){assert(p);}
    bool trial(U c,U z,U support,U x,U y=0,U w=0)const{
        Little space;space.add(x);space.add(y);space.add(w);
        for(;support;support-=first(support))space.add(b.v[lo(support)]);
        for(U j=possible[c][z];j;j-=first(j)){
            if(space.has(F[lo(j)][z]))return true;
        }
        return false;
    }
    bool seedTest(int chart){
        // The right kernel of a rank-two residual meets the last B column.
        // Test the corresponding subset equations directly. No preliminary span tests.
        seeds.clear();bool found=false;
        L atoms[14];
        for(int j=0;j<14;j++)atoms[j]=rectangle<9>(b.a[j],b.v[j]);
        constexpr L goal=(L(1)<<6)|(L(1)<<16)|(L(1)<<26);
        for(U z=1;z<8;z++){
            Kernel h;U pivot;
            for(int j=0;j<14;j++)h.put(par(b.v[j]>>6,z)?b.a[j]:0,bit(j));
            if(!h.represent(z,pivot))continue;
            found=true;
            h.all(pivot,[&](U m){
                L residual=goal;
                for(U t=m;t;t-=first(t))residual^=atoms[lo(t)];
                U a=0,l=0;
                while(residual){
                    U y=residual&511;residual>>=9;
                    if(!y||a==y||l==y||(a^l)==y)continue;
                    if(!a)a=y;else if(!l)l=y;else return;
                }
                assert(a);seeds.push_back(m);
            });
        }
        if(found)totals.arms++;
        if(!seeds.empty()){
            sort(seeds.begin(),seeds.end());seeds.erase(unique(seeds.begin(),seeds.end()),seeds.end());
            U order[14];for(U i=0;i<14;i++)order[i]=i;
            sort(order,order+14,[&](U j,U k){return 64*b.r[j]+b.a[j]<64*b.r[k]+b.a[k];});
            for(U m:seeds){
                U v=0;
                L t=goal;
                for(int j=0;j<14;j++)if(m&bit(order[j])){v|=bit(j);t^=atoms[order[j]];}
                Little span;
                for(L a=t;a;a>>=9)span.add(a&511);
                int d=count_if(span.row,span.row+9,[](U i){return i!=0;});
                assert(d==1||d==2);totals.rank1+=d==1;totals.seeds++;
                p<<chart<<" "<<v<<" "<<d;
                for(U j:order)p<<" "<<b.a[j]<<" "<<b.v[j]<<" "<<b.r[j];
                p<<"\n";
            }
        }
        return found;
    }
    void extras(){
        points.clear();
        // Project the five output coordinates first. Each nonempty relation recovers its V
        // by contracting any occupied row. This is the opposite elimination to broad.cpp.
        for(U r=31;r;r--){
            Kernel h;
            for(int j=0;j<14;j++)h.put(rectangle<9>(four[r][b.r[j]],b.v[j]),bit(j));
            h.all(0,[&](U t){
                if(!t)return;
                U v=0;
                for(U z=t;z;z-=first(z)){
                    int j=lo(z);if(b.r[j]&first(r))v^=b.v[j];
                }
                assert(v);points.push_back({r,v,t});
            });
        }
        assert(points.size()>=14);totals.points+=points.size();
    }
    U subset(U m)const{
        U y=0;for(;m;m-=first(m))y^=b.v[lo(m)];
        return y;
    }
    void form(U c,U m){
        totals.queries++;
        options.clear();
        for(auto t:points){
            U y=subset(m&t.mask);
            if(U z=D[c][y])options.push_back({t.r,t.v,t.mask,z});
            if(U z=D[c][y^t.v])options.push_back({t.r|32,t.v,t.mask,z});
        }
        U n=options.size();
        if(!n)return;
        for(U z=1;z<8;z++)options.push_back({32,F[c][z],0,z});
        // Select nonzero directions first. Success for any nonempty subset suffices.
        Bundle header{};header[0]=c;
        for(U i=0;i<14;i++)header[i+1]=b.r[i]|(((m>>i)&1)<<5);
        sort(header.begin()+1,header.begin()+15);
        for(U i=0;i<n;i++){
            auto a=options[i];bool hasA=trial(c,a.delta,a.support,a.value);
            for(U j=i+1;j<n+7;j++){
                auto l=options[j];U z=a.delta^l.delta;
                if(!z)continue;
                U t=a.support^l.support;
                bool small=hasA||trial(c,l.delta,l.support,l.value)||trial(c,z,t,a.value,l.value);
                for(U k=j+1;k<n+7;k++){
                    auto r=options[k];U x=r.delta;
                    if(x==a.delta||x==l.delta||x==z)continue;
                    totals.tried++;
                    if(!small&&!trial(c,x,r.support,r.value)&&
                       !trial(c,x^a.delta,r.support^a.support,r.value,a.value)&&
                       !trial(c,x^l.delta,r.support^l.support,r.value,l.value)&&
                       !trial(c,x^z,r.support^t,r.value,a.value,l.value))continue;
                    Bundle w=header;
                    for(auto [at,v]:{pair{15,a.word},pair{16,l.word},pair{17,r.word}}){
                        while(at>1&&w[at-1]>v){w[at]=w[at-1];--at;}
                        w[at]=v;
                    }
                    if(adjacent_find(w.begin()+1,w.end())==w.end())continue;
                    totals.kept++;answers.insert(w);
                }
            }
        }
    }
    void operator()(int id,const Labels& row){
        totals.bases++;b=row;bool h=seedTest(id);
        for(int i=0;i<14;i++)assert(b.a[i]&&b.v[i]&&b.r[i]&&b.v[i]<512);
        extras();
        for(U c=1;c<8;c++){
            for(U z=1;z<8;z++)possible[c][z]=eligible[c][h];
            Kernel eq;
            for(int i=0;i<14;i++)eq.put(rectangle<6>(b.a[i],bottom[c][b.v[i]]),bit(i));
            eq.all(0,[&](U m){form(c,m);});
        }
    }
    void write(int i){
        auto t=totals;
        cerr<<i<<" bases "<<t.bases<<" arm "<<t.arms<<" rank1 "<<t.rank1<<" seeds "<<t.seeds
            <<" points "<<t.points<<" queries "<<t.queries<<" triples "<<t.tried<<" passed "<<t.kept
            <<" distinct "<<answers.size()<<" sec "<<(double(clock())/CLOCKS_PER_SEC)<<endl;
    }
};
int main(int argc,char** argv){
    assert(argc==5);setup();
    ifstream input(argv[1]);assert(input);
    int start=stoi(argv[2]),end=stoi(argv[3]),idx=0;
    Scan work(argv[4]);
    for(string line;getline(input,line);idx++){
        if(idx<start||idx>=end)continue;
        Tree t;t.read(line);assert(int(t.index)==idx);t.each(work);
        work.write(idx);
    }
    assert(input.eof()&&idx==58&&start>=0&&end<=58&&end>start);
    work.p.close();assert(work.p);
    vector<Bundle> v(work.answers.begin(),work.answers.end());sort(v.begin(),v.end());
    for(auto u:v){
        bool first=true;
        for(auto a:u){if(!first)cout<<" ";cout<<int(a);first=false;}
        cout<<"\n";
    }
    cout.flush();assert(cout);
}
