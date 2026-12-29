// Direct small oracles for rank-update pruning, tagged equations and full missing-bit masks.
#include <ctime>
#include <pthread.h>
#include "solve.hpp"
using namespace m55a;
namespace earlier {
#include "bound14.hpp"
}
static unsigned explicitRank(const m55a::Matrix& a){
    // Span by doubling a list of actual vectors, not the solvers' echelon code.
    bool seen[512]{};seen[0]=true;
    unsigned values[512]{};unsigned n=1;
    for(unsigned x:a)if(!seen[x]){
        for(unsigned i=0;i<n;i++){
            unsigned y=x^values[i];
            assert(!seen[y]);seen[y]=true;values[i+n]=y;
        }
        n*=2;
    }
    return countr_zero(n);
}
static bool inPool(const Pool& p,unsigned x){return p.w[x/64]>>(x%64)&1;}
static bool inLegacy(const earlier::Set& p,unsigned x){return p.a[x/64]>>(x%64)&1;}
static void rankChecks(){
    earlier::init();prepare();
    L tried=0,dead=0;
    vector<Vec> sets={{1,2,4},{256,16,1},{0x119,0x142,0x184},{0x196,0x113,0x147}};
    for(U pass=0;pass<sets.size();pass++){
        auto a=sets[pass],b=sets[(pass+1)%sets.size()];
        assert(basis(a).rank()==3&&basis(b).rank()==3);
        auto u=span(a),v=span(b);
        for(U h=1;h<512;h++)if(basis(a).rem(h)){u.push_back(h);break;}
        for(U h=1;h<512;h++)if(basis(b).rem(h)){v.push_back(h);break;}
        assert(u.size()==9&&v.size()==9);
        for(unsigned mask=0;mask<512;mask++){
            m55a::Matrix m{};
            for(U j=0;j<9;j++)if(mask&bit(j))toggle(m,a[j/3],b[j%3]);
            int r=explicitRank(m);assert(m55a::rank(m)==r);
            auto col=transpose9(m);
            for(int n=0;n<=11;n++){
                Rule q;bool ok=q.setup(m,n);
                earlier::Bound p;int alt=p.make(col,n);
                assert(ok==(n>=r)&&ok==(alt>=0));
                if(!ok){dead++;continue;}
                if(!n)continue;
                for(unsigned i=1;i<u.size();i++)for(unsigned j=1;j<v.size();j++){
                    auto x=u[i],y=v[j];auto z=m;toggle(z,x,y);
                    bool correct=explicitRank(z)<U(n);
                    bool admissible=true;
                    if(q.slack==0&&(!inPool(q.u,x)||!inPool(q.v,y)))admissible=false;
                    if(admissible&&q.slack<2){
                        auto pool=::all;
                        q.apply(y,pool);admissible=inPool(pool,x);
                    }
                    assert(correct==admissible);
                    bool other=true;
                    if(alt&&p.tight&&(!inLegacy(p.column(),x)||!inLegacy(p.row,y)))other=false;
                    if(other&&alt){
                        auto ys=earlier::nonzero;p.restrict(x,ys);other=inLegacy(ys,y);
                    }
                    assert(other==correct);tried++;
                }
            }
        }
    }
    cout<<"rank choices "<<tried<<" over-budget cases "<<dead<<endl;
}
static void equations(){
    U seed=0x90dc;L systems=0,solutions=0;
    auto rnd=[&](){seed^=seed<<13;seed^=seed>>17;return seed^=seed<<5;};
    for(int n=0;n<=14;n++)for(int trial=0;trial<64;trial++){
        unsigned count=trial%(n+4),hidden=rnd()&(bit(n)-1);
        vector<Dyad> rows;
        Affine sys;bool pass=true;
        for(unsigned i=0;i<count;i++){
            U p=rnd()&(bit(n)-1),b=parity(p,hidden);
            if(trial%3==1)b=rnd()&1;
            if(trial%3==2&&i+1==count)p=0,b=1;
            rows.push_back({p,b});
            if(pass)pass=sys.eq(p,b);
        }
        vector<bool> visited(bit(n));
        if(pass)sys.each(n,[&](unsigned value){
            assert(value<bit(n)&&!visited[value]);visited[value]=true;solutions++;
        });
        bool exists=false;
        for(U x=0;x<bit(n);x++){
            bool good=true;for(auto [a,b]:rows)if(parity(a,x)!=b){good=false;break;}
            assert(visited[x]==good);exists|=good;
        }
        assert(pass==exists);systems++;
    }
    cout<<"affine systems "<<systems<<" solutions "<<solutions<<endl;
}
static void allMasks(const Terms& ts,U f,Dyad c,int kind){
    auto possibly=masks2(ts,f,c);assert(is_sorted(possibly.begin(),possibly.end()));
    auto m=slice(f);toggle(m,c.first,c.second);
    U cnt[3]{};unsigned n=0;
    for(U step=0;step<bit(ts.size());step++){
        if(step){auto [u,v,w]=ts[first(step)];toggle(m,u,v);}
        int r=m55a::rank(m);if(r>2)continue;
        assert(binary_search(possibly.begin(),possibly.end(),step^(step>>1)));
        cnt[r]++;n++;
    }
    assert(possibly.size()==n&&cnt[kind]>0);
    cout<<ts.size()<<" slots, mode "<<kind<<" complete masks "<<cnt[0]<<" "<<cnt[1]<<" "<<cnt[2]<<endl;
}
int main(int argc,char**argv){
    assert(argc==2);general();rankChecks();equations();
    Terms artificial;
    for(int j=0;j<3;j++)artificial.push_back({bit(j),bit(3*j),1});
    allMasks(artificial,1,{0,0},0);
    ifstream in(argv[1]);assert(in);
    string line;int n=0;
    while(getline(in,line)){
        istringstream data(line);U f,i,j;int size,kind;
        assert(data>>size>>f>>i>>j>>kind&&(size==17||size==19)&&kind>=0&&kind<=2);
        auto ts=readTerms(data,size);
        allMasks(ts,f,{i,j},kind);n++;
    }
    assert(in.eof()&&n==4);
}
