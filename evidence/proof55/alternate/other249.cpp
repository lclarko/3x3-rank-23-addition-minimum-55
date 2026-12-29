// A second proof of the type-249 implication. All 1575 literal deletions,
// with one input chosen first by a low-hit contraction and a five-dimensional quotient.
#include "independent.hpp"
#include <ctime>
using namespace checkgeom;
using namespace std;
using Long=array<U,15>;
using Short=array<U,14>;
using List=array<U,32>;
static U cell(U w){return (w&7)|((w&48)>>1);}
static L times(U a,U b,int d){
    L t=0;for(;a;a=remove(a))t|=L(b)<<(d*group(a));return t;
}
static U target(int j){
    int i=j/3,k=j%3;
    return bit(6*i+k)|bit(6*(i==0?1:i+2)+3+k);
}
static U image(U z){
    for(int i=0;i<9;i++)if(z&bit(6*(i/3)+i%3))z^=target(i);
    U q=0;
    for(int j=0;j<3;j++)q|=((z>>(6*j+3))&7)<<(3*j);
    return q|((z>>18)<<9);
}
struct Tagged{
    L rows[45]{};U path[45]{},piv=0;
    bool put(L x,U m=0){
        while(x){
            int h=int(bit_width(x))-1;
            if(!rows[h]){rows[h]=x;path[h]=m;piv++;return true;}
            x^=rows[h];m^=path[h];
        }
        return false;
    }
    U uses(L x)const{
        U q=0;while(x){
            int h=int(bit_width(x))-1;
            if(!rows[h])return 0;
            q^=path[h];x^=rows[h];
        }
        return q;
    }
};
static U vectors[32][64],hit[1<<21];
static vector<P> pre[1<<21];
static void init(){
    for(int j=0;j<9;j++)assert(image(target(j))==0);
    for(U w=1;w<32;w++)for(U x=1;x<64;x++){
        U q=vectors[w][x]=image(U(times(w,x,6)));assert(q);
        hit[q]|=bit(w);pre[q].push_back(P(64*w+x));
    }
}
struct Sub{
    List v{};
    int n=1;
    bool add(U x){
        for(int i=0;i<n;i++)if(v[i]==x)return false;
        assert(n<=16);for(int i=0;i<n;i++)v[i+n]=v[i]^x;
        n*=2;return true;
    }
};
struct Count{L queries=0,seen=0,minima=0,solved=0,contacts=0,s3=0,s4=0,s5=0;};
struct Work{
    Short words{},w{},u{};
    U needed=0;L extensions=0;
    Count& cnt;
    set<List> finished;set<Short> records;
    vector<U> extras;
    explicit Work(const Short& q,Count& t):words(q),cnt(t){}
    void record(const Tagged& a){
        if(!records.insert(u).second)return;
        ++cnt.minima;
        Short v{};Tagged both;
        for(int j=0;j<9;j++){
            U m=a.uses(target(j));assert(m);
            for(;m;m=remove(m))v[group(m)]|=bit(j);
        }
        for(int j=0;j<14;j++)assert(v[j]&&both.put(times(w[j],v[j],9),bit(j)));
        // Test all possible deleted V values by membership. One surviving
        // expansion with at least two independent V values is enough.
        for(L p=want;p;p&=p-1){
            int x=countr_zero(p);L bit0=flag(x);
            if(extensions&bit0)continue;
            for(U y=1;y<512;y++){
                U mask=both.uses(times(cell(x),y,9));bool good=false;
                for(;mask;mask=remove(mask))if(v[group(mask)]!=y)good=true;
                if(good){extensions|=bit0;break;}
            }
        }
    }
    void select(int j,const vector<U> pool[32],const Tagged& t){
        if(j==14){record(t);return;}
        U least=j&&w[j]==w[j-1]?u[j-1]+1:1;
        for(U x:pool[w[j]])if(x>=least){
            auto next=t;if(!next.put(times(w[j],x,6),bit(j)))continue;
            u[j]=x;select(j+1,pool,next);
        }
    }
    void check(List d){
        ++cnt.seen;
        U seen=0;for(auto z:d)seen|=hit[z];
        if((needed&seen)!=needed)return;
        sort(d.begin(),d.end());if(!finished.insert(d).second)return;
        vector<U> pool[32];
        for(auto a:d)for(auto b:pre[a])pool[b/64].push_back(b%64);
        for(int j=0;j<14;j++){
            int k=j;while(j<13&&w[j+1]==w[k])j++;
            if(int(pool[w[k]].size())<=j-k)return;
        }
        select(0,pool,{});
    }
    void extend(Sub a){
        assert(a.n>=8);
        if(a.n==32){cnt.s5++;check(a.v);return;}
        if(a.n==8)cnt.s3++;else cnt.s4++;
        for(size_t j=0;j<extras.size();j++){
            auto t=a;if(!t.add(extras[j]))continue;
            if(t.n==32)check(t.v);
            else for(size_t l=j+1;l<extras.size();l++){
                auto q=t;if(q.add(extras[l]))check(q.v);
            }
        }
    }
    struct Probe{U q,total,required;};
    vector<Probe> probes;
    U support[4]{};
    int n=0;
    // Any unchosen slot can enlarge a projected span by at most one.
    bool possible(const U firsts[4])const{
        for(auto test:probes){
            Low found;int remaining=test.total;
            for(int j=0;j<n;j++)if(dot(test.q,support[j])){
                found.put(firsts[j]);remaining--;
            }
            if(test.required){
                int begin=popcount(found.piv);
                for(int j=0;j<3;j++)found.put((test.required&1?1:0)*bit(j)|(test.required&2?8:0)*bit(j));
                if(popcount(found.piv)>begin+remaining)return false;
            }else if(popcount(found.piv)+remaining<6)return false;
        }
        return true;
    }
    L want=0;
    L solve(L targetWords){
        want=targetWords;cnt.queries++;
        U chi=0,row=0;int best=20;
        for(U q=1;q<64;q++)if(!dot(q,10)){
            U a=q&7,b=q>>3;
            int m=0;for(U x:words)m+=dot(q,x);
            bool single=!a||!b||a==b;
            assert(m>=(single?3:6));
            U markedRow=single?U(bool(a))+2*U(bool(b)):0;
            probes.push_back({q,U(m),markedRow});
            if(single&&m<best){chi=q;row=markedRow;best=m;}
        }
        assert(best==3||best==4);
        U other=row==1?2:1;
        for(int j=0;j<14;j++){
            U x=words[j];w[j]=cell(x);needed|=bit(w[j]);
            if(dot(chi,x))support[n++]=x;
            else for(U z=1;z<=63;z++)extras.push_back(vectors[w[j]][z]);
        }
        sort(w.begin(),w.end());sort(extras.begin(),extras.end());
        extras.erase(unique(extras.begin(),extras.end()),extras.end());
        assert(n==best);
        for(U dep=(n==4);dep<(n==4?16u:1u);dep++){
            int placed=0;
            U index=dep?U(bit_width(dep)-1):4;
            U p[4]{};
            for(int j=0;j<n;j++)if(U(j)!=index)p[j]=bit(placed++);
            assert(placed==3);
            if(dep)for(U j=0;j<index;j++)if(dep&bit(j))p[index]^=p[j];
            for(U h=0;h<(dep?106u:1u);h++){
                U pattern=h?1+(h-1)%15:0,dir=h?1+(h-1)/15:0;
                if(h&&!dot(dep,pattern))continue;
                Tagged basis;Sub q;U selected[4]{};
                bool passes=true;
                for(int j=0;j<n;j++){
                    U r=p[j],s=pattern&bit(j)?dir:0;
                    U v=((row&1)?r:0)^((row&2)?r<<3:0)^((other&1)?s:0)^((other&2)?s<<3:0);
                    U x=cell(support[j]);selected[j]=v;
                    if(!v||!basis.put(times(x,v,6))){passes=false;break;}
                    q.add(vectors[x][v]);
                }
                if(passes&&possible(selected))extend(q);
            }
        }
        cnt.solved+=!records.empty();cnt.contacts+=bool(extensions);
        return extensions;
    }
};
struct Table{
    const Space& h;
    vector<U> possible;
    struct Cut{L members;int max,lb;};
    vector<Cut> tests;
    map<Long,L> admitted;map<Short,L> deletions;
    explicit Table(const Space& s):h(s){
        constexpr U x=10;
        assert(h.full[x]==80&&h.id==410&&h.type(x)==249);
        for(auto&[p,j]:h.supra)if(has(p,x)){
            L values=p[0];int max=(j==89?10:h.tab.capacity[j])-8;
            int lb=h.tab.bound[j];assert(max>=0&&max+lb<=15);
            tests.push_back({values,max,lb});
            if(popcount(values)==4){
                U y=countr_zero(values&~(L(1)|flag(x)));
                assert(y<(y^x));assert(max==0||max==2);
                if(max)possible.push_back(y);
            }
        }
        assert(tests.size()==374&&possible.size()==15);
        sort(tests.begin(),tests.end(),[](const Cut& a,const Cut& b){
            return a.max*popcount(b.members)<b.max*popcount(a.members);
        });
    }
    L visits=0,passes=0;
    static Short erase(const Long& w,int which){
        Short z;int at=0;
        for(int i=0;i<15;i++)if(i!=which)z[at++]=w[i];
        return z;
    }
    void trial(L one,L two){
        visits++;
        L eligible=one;
        for(auto [s,r,lb]:tests){
            int m=popcount(s&one)+popcount(s&two);
            if(m>r)return;
            if(15-m==lb)eligible&=s;
        }
        ++passes;
        Low e;for(L y=eligible;y;y&=y-1)e.put(countr_zero(y));
        int count=popcount(eligible)+popcount(eligible&two);
        if(count<popcount(e.piv)+2)return;
        Long w{};int j=0;
        for(L a=one;a;a&=a-1){U x=countr_zero(a);w[j++]=x;if(two&flag(x))w[j++]=x;}
        assert(j==15&&admitted.emplace(w,eligible).second);
        for(int i=0;i<15;i++)if(flag(w[i])&eligible)deletions[erase(w,i)]|=flag(w[i]);
    }
    void visit(int pos,int need,L one=0,L two=0){
        if(!need){trial(one,two);return;}
        if(need>2*pos)return;
        L p=flag(possible[pos-1]);
        for(int j=0;j<=min(need,2);j++)visit(pos-1,need-j,one|(j?p:0),two|(j==2?p:0));
    }
    void solve(){
        Count t;int step=0;
        visit(15,15);
        cout<<"profiles "<<visits<<" "<<passes<<" "<<admitted.size()<<" deletions "<<deletions.size()<<endl;
        for(auto& [w,m]:deletions){
            Work q(w,t);
            m=q.solve(m);
            if(++step%200==0)cerr<<step<<" tested "<<t.seen<<" positive "<<t.solved<<" updates "<<t.contacts<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        cout<<"shortened "<<t.queries<<" positives "<<t.solved<<" with contacts "<<t.contacts
            <<" anchored bases "<<t.minima<<" spaces tested "<<t.seen<<" at 3 4 5 "<<t.s3<<" "<<t.s4<<" "<<t.s5<<endl;
        int best=0;
        for(auto& [w,e]:admitted){
            Low a;int n=0;
            for(int j=0;j<15;j++)if(e&flag(w[j])&&deletions.at(erase(w,j))&flag(w[j])){n++;a.put(w[j]);}
            best=max(best,n-popcount(a.piv));
        }
        cout<<"maximum remaining deficit "<<best<<endl;
        assert(visits==1787607&&passes==80759&&admitted.size()==497);
        assert(t.queries==1575&&t.solved==48&&t.contacts==0&&best==0);
    }
};
int main(int argc,char** argv){
    assert(argc==2);init();Atlas a(argv[1]);Space s(a,410,argv[1]);Table c(s);c.solve();
}
