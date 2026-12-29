// Independently enumerate H lists in five types. Prefer the largest collision type,
// fix the greatest image of its letter, expand all assignments in 64 lanes.
#include "dyad_test.hpp"
#include <ctime>
using namespace std;
using namespace checkgeom;
using Row=Bundle<17>;
using Half=array<Q,15>;
static L allowed[64][64][7];
void prep(){
    for(U m=0;m<64;m++)for(U f=0;f<64;f++)for(int r=0;r<7;r++)
        for(U z=0;z<64;z++)if(popcount(m&(f^z))<=r)allowed[m][f][r]|=flag(z);
}
struct Fine{L cells,direct;int r;};
struct Rule{U a,b;int cap;};
struct Place{int cap;U letter;};
struct Counts{L steps=0,leaves=0,clean=0,splits=0;};
struct Split{
    Counts totals;
    const Space& h;
    const Allowed& ok;
    U x;int d,size,kind;
    vector<Place> bins;
    int slack[400]{},suffix[34]{};
    vector<int> contains[64];
    vector<Fine> guards;
    vector<Perm> symmetry;
    set<Row> answers,unseen;
    int room[64]{};
    explicit Split(const Space& s,const Allowed& o,U mark,int times):
        h(s),ok(o),x(mark),d(times),size(17-d),kind(s.type(mark)){
        for(U z=1;z<64;z++){
            int t=h.type(z);
            room[z]=h.tab.capacity[t]-6;
            if(t>kind&&t!=249)room[z]=min(room[z],1);
        }
        assert(room[x]>=d);
        for(auto& p:h.groupMaps)if(p[x]==x){
            Perm mapped{};
            for(int j=1;j<64;j++)mapped[j]=Q(min(U(p[j]),p[j]^x));
            symmetry.push_back(mapped);
        }
        int q=0;L all=0;
        for(U y=1;y<64;y++)if(y<(y^x)){
            Pair p{1|flag(y)|flag(x)|flag(y^x),0};
            int n=min(room[y]+room[y^x],h.tab.capacity[h.supra.at(p)]-6-d);
            assert(n>=0&&n<=4);
            if(n){bins.push_back({n,y});all|=flag(y);}
        }
        for(auto& [p,cap]:h.cuts){
            if(has(p,x)){
                assert(cap>=d&&q<400);
                slack[q]=cap-d;
                for(U r=0;r<bins.size();r++)if(has(p,bins[r].letter))contains[bins[r].letter].push_back(q);
                ++q;
            }else{
                L first=all&p[0],both=first;
                for(auto [n,y]:bins)if(has(p,y^x)){assert(!(first&flag(y)));both|=flag(y);}
                int available=0;
                for(auto [n,y]:bins)if(both&flag(y))available+=min(n,room[(first&flag(y))?y:y^x]);
                if(available>cap)guards.push_back({both,first,cap});
            }
        }
        assert(q==374);
        for(auto [n,y]:bins)for(U z:{y,y^x})
            guards.push_back({flag(y),z==y?flag(y):0,room[z]});
        // Decreasing bin capacity and decreasing label decide iteration order only.
        sort(bins.begin(),bins.end(),[](auto a,auto b){return tie(a.cap,a.letter)>tie(b.cap,b.letter);});
        for(int j=int(bins.size())-1;j>=0;j--)suffix[j]=suffix[j+1]+bins[j].cap;
    }
    void expand(Half e){
        ++totals.leaves;
        smallOrder(e,size);
        for(auto& p:symmetry){
            Half q{};
            for(int i=0;i<size;i++)q[i]=p[e[i]];
            smallOrder(q,size);
            if(q>e)return;
        }
        totals.clean++;
        U at[64]{};L layers[4]{};
        for(int i=0;i<size;i++){
            layers[popcount(at[e[i]])]|=flag(e[i]);at[e[i]]|=bit(i);
        }
        vector<Rule> test;
        for(auto [mask,direct,cap]:guards){
            int n=0;for(auto y:layers)n+=popcount(y&mask);
            if(n<=cap)continue;
            U a=0,b=0;
            for(L z=mask&layers[0];z;z&=z-1){
                U m=at[countr_zero(z)];a|=m;
                if(z&-z&direct)b|=m;
            }
            assert(n==popcount(a));test.push_back({a,b,cap});
        }
        // Every one of the 2^(17-d) binary lifts of the surviving bins.
        Row v{};for(int i=size;i<17;i++)v[i]=Q(x);
        for(U high=0;high<bit(size-6);high++){
            L set=~L(0);
            for(auto [a,b,c]:test){
                int budget=c-popcount(((high<<6)^b)&a&~63u);
                if(budget<0){set=0;break;}
                if(budget<6)set&=allowed[a&63][b&63][budget];
                if(!set)break;
            }
            for(;set;set&=set-1){
                totals.splits++;
                U w=(high<<6)+countr_zero(set);
                for(int i=0;i<size;i++)v[i]=Q(e[i]^((w&bit(i))?x:0));
                auto row=v;
                smallOrder(row);unseen.insert(row);
            }
        }
    }
    void assign(int pos,int left,Half v){
        ++totals.steps;
        if(left>suffix[pos])return;
        if(left==0){expand(v);return;}
        auto [n,y]=bins[pos];
        n=min(n,left);
        for(int j:contains[y])n=min(n,slack[j]);
        for(int t=max(0,left-suffix[pos+1]);t<=n;t++){
            for(int j:contains[y])slack[j]-=t;
            fill_n(v.begin()+size-left,t,Q(y));
            assign(pos+1,left-t,v);
            for(int j:contains[y])slack[j]+=t;
        }
    }
    void run(){
        assign(0,size,{});
        for(auto& w:unseen)if(ok.pass(w))answers.insert(h.least(w));
        auto t=totals;
        cerr<<h.id<<" type "<<kind<<" x "<<x<<" times "<<d<<" nodes "<<t.steps<<" totals "<<t.leaves
            <<" representatives "<<t.clean<<" splits "<<t.splits<<" unique "<<unseen.size()<<" kept "<<answers.size()
            <<" seconds "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==3);prep();string dir=argv[1];int id=stoi(argv[2]);Atlas a(dir);
    Space h(a,id,dir);Tests tests;Allowed local(h,tests);
    set<Row> found;L totals=0,lifts=0;
    for(U x=63;x;x--){
        int k=h.type(x),n=a.capacity[k]-6;
        if(k==249||n<2)continue;
        if(any_of(h.groupMaps.begin(),h.groupMaps.end(),[&](auto& p){return p[x]>x;}))continue;
        for(int s=n;s>=2;s--){
            Split choice(h,local,x,s);choice.run();
            found.insert(choice.answers.begin(),choice.answers.end());
            totals+=choice.totals.clean;lifts+=choice.totals.splits;
        }
    }
    auto expected=h.read<17>(dir+"/a"+to_string(id)+".tsv");
    if(id==414||id==427||id==428)expected.merge(h.read<17>(dir+"/sa"+to_string(id)+".tsv"));
    cout<<"H "<<id<<" totals "<<totals<<" lifts "<<lifts<<" normalized "<<found.size()<<" expected "<<expected.size()<<endl;
    assert(found==expected);
}
