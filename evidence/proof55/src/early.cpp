// Rebuild the finite steps of two geometric lemmas using only Original as scientific data.
#include "bound14.hpp"
#include <sstream>
template<int L> struct Basis{
    array<U,L> rows{};
    int size=0;
    bool add(U x){
        while(x&&rows[ix(x)])x^=rows[ix(x)];
        if(!x)return false;
        int l=ix(x);rows[l]=x;size++;return true;
    }
    array<U,L> reduced(){
        for(int j=L-1;j>=0;j--)for(int i=0;i<j;i++)if(rows[i]>>j&1)rows[i]^=rows[j];
        return rows;
    }
};
void ninety(){
    vector<U> fibre[4096],q;set<U> desired;
    for(U t=1;t<8;t++)for(U s=1;s<64;s++){
        U x=(t&1?s:0)^(t&2?s<<6:0)^(t&4?s<<12:0);
        U image=((x>>6)&63)^((x&7)<<3)^((x>>12)<<6)^(((x>>3)&7)<<6);
        assert(image);
        if(fibre[image].empty())q.push_back(image);
        fibre[image].push_back(x);
        if((t==1&&(s&7)==s>>3)||(t==5&&s<8)||(t==3&&!(s&7)))desired.insert(x);
    }
    assert(desired.size()==21);
    B tri=0,anchored=0;
    // No orbit pruning. All bases of three distinct nonzero projected elementary vectors.
    for(U i=0;i<q.size();i++)for(U j=0;j<i;j++)for(U k=0;k<j;k++){
        U a=q[i],b=q[j],c=q[k];if(!(a^b^c))continue;
        tri++;
        U group[]={a,b,c,a^b,b^c,a^c,a^b^c};
        U n=0;for(auto x:group)n+=fibre[x].size();if(n<9)continue;
        Basis<18> span;
        for(auto x:group)for(U z:fibre[x])span.add(z);
        if(span.size<9)continue;
        assert(span.size==9&&n==21);
        for(auto x:group)for(U z:fibre[x])assert(desired.count(z));
        for(U z:{1u,2u,4u}){assert(!span.add(z^(z<<9)));assert(!span.add((z<<12)^(z<<3)));}
        anchored++;
    }
    assert(anchored);
    cout<<"90 elementary points 441, projected values "<<q.size()<<", independent triples "<<tri<<", successful triples "<<anchored<<", one 21-point space"<<endl;
}
using Words=vector<U>;
using Coords=array<U,9>;
struct Profile{int number,cap,lower;};
static map<Coords,Profile> reference;
static vector<array<U,512>> stabilizer;
static vector<U> gl;
constexpr U project(U x){return (x&~23u)^((x&16)?64u:0u);}
constexpr U unpack(U x){return ((x&1)<<3)|((x&30)<<4);}
Profile identify(const Words& b){
    for(U i:gl)for(U j:gl)for(bool t:{false,true}){
        Basis<9> z;
        for(U v:b)z.add(mul(mul(i,t?transpose3(v):v),j));
        auto it=reference.find(z.reduced());
        if(it!=reference.end())return it->second;
    }
    assert(false);
}
struct Test{U outside;int min,lower;};
struct Census{
    vector<Test> tests;
    vector<U> bins;
    vector<Words> profiles;
    int leaves=0,passes=0;
    map<pair<int,int>,int> histogram;
    void init_table(string dir){
        ifstream f(dir+"/original.tsv");int id,c,n,r;
        while(f>>id>>c>>n){
            Basis<9> sp;
            for(int i=0;i<n;i++){U v;assert(f>>v);assert(sp.add(v));}
            assert(f>>r);assert(id==int(reference.size()));reference[sp.reduced()]={id,c,r};
        }
        assert(f.eof()&&reference.size()==496);
        for(U i=1;i<=511;i++)if(rank3(i)==3)gl.push_back(i);
        assert(gl.size()==168);
        Words D={1,2,4,80};assert(identify(D).number==249);
        for(U i:gl)for(U j:gl){
            bool keep=true;
            for(U v:D)if(project(mul(mul(i,v),j)))keep=false;
            if(!keep)continue;
            array<U,512> table{};
            for(U v=0;v<512;v++)table[v]=project(mul(mul(i,v),j));
            stabilizer.push_back(table);
        }
        assert(stabilizer.size()==96);
        sort(stabilizer.begin(),stabilizer.end());
        stabilizer.erase(unique(stabilizer.begin(),stabilizer.end()),stabilizer.end());
        assert(stabilizer.size()==24);
        vector<U> spaces{1};set<U> done{1};
        for(U k=0;k<spaces.size();k++)for(U x=1;x<32;x++)if(!(spaces[k]&bit(x))){
            U acc=spaces[k];
            for(U t=spaces[k];t;t&=t-1)acc|=bit(x^ix(t));
            if(done.insert(acc).second)spaces.push_back(acc);
        }
        assert(spaces.size()==374);
        map<int,int> types;
        for(U s:spaces)if(s!=1&&~s){
            Words plus=D;
            for(U t=s^1;t;t&=t-1)plus.push_back(unpack(ix(t)));
            auto p=identify(plus);
            if(popcount(s)==2){
                types[p.number]++;
                if(p.number==89||p.number==90){
                    p.cap=10;bins.push_back(ix(s^1));
                }else assert(p.cap==8);
            }
            tests.push_back({~s,23-p.cap,p.lower});
        }
        assert(bins.size()==15&&tests.size()==372);
        assert((types==map<int,int>{{89,3},{90,12},{88,3},{91,1},{92,12}}));
        sort(tests.begin(),tests.end(),[](auto x,auto y){return x.min*popcount(y.outside)>y.min*popcount(x.outside);});
        cout<<"249 all 372 superspace caps and lower bounds located by literal invertible actions"<<endl;
    }
    void census(int k,int need,U taken=0,U twice=0){
        if(need>2*(int(bins.size())-k))return;
        if(!need){
            leaves++;
            U eligible=taken;
            for(auto t:tests){
                int n=popcount(taken&t.outside)+popcount(twice&t.outside);
                if(n<t.min)return;
                if(n==t.lower)eligible&=~t.outside;
            }
            passes++;
            Basis<5> e;for(U t=eligible;t;t&=t-1)e.add(ix(t));
            int n=popcount(eligible)+popcount(eligible&twice);
            histogram[{e.size,n}]++;
            if(n>=e.size+2){
                Words w;
                for(U j=1;j<32;j++){
                    if(taken>>j&1)w.push_back(unpack(j));
                    if(twice>>j&1)w.push_back(unpack(j));
                }
                assert(w.size()==15);profiles.push_back(w);
            }
            return;
        }
        U h=bit(bins[k]);
        census(k+1,need,taken,twice);
        census(k+1,need-1,taken|h,twice);
        if(need>1)census(k+1,need-2,taken|h,twice|h);
    }
};
pair<Words,int> minimal(const Words& a){
    Words best;int g=-1;
    for(int i=0;i<int(stabilizer.size());i++){
        Words t;for(auto x:a)t.push_back(stabilizer[i][x]);
        sort(t.begin(),t.end());
        if(g<0||t<best){g=i;best=t;}
    }
    return {best,g};
}
// A deletion search with no echelon constraint. All ordered minima up to the inner frame.
struct Solve14{
    Words words;
    vector<Matrix> residual;
    vector<U> support;
    W u[14]{},v[14]{};
    int nodes=0,solutions=0;
    set<U> contacts;
    int individual=0;
    void record(){
        solutions++;
        // Every nonempty partial sum of the fourteen R tensor V pairs. Any deleted
        // pair must be one such nonzero elementary point. Use the actual V-rank.
        U r[9]{};
        for(U n=1;n<bit(14);n++){
            U i=ix(n);
            for(U z=words[i];z;z&=z-1)r[ix(z)]^=v[i];
            U a=0,b=0;
            for(U j=0;j<9;j++)if(r[j]){
                if(!b)b=r[j];
                if(r[j]!=b){a=0;break;}
                a|=bit(j);
            }
            assert(b);
            if(!a)continue;
            Basis<9> p;p.add(b);
            for(U m=n^(n>>1);m;m&=m-1)p.add(v[ix(m)]);
            if(p.size>=2)contacts.insert(a);
            else individual++;
        }
    }
    void update(int j){
        for(U i=0;i<support.size();i++)if(support[i]>>j&1)
            for(U z=v[j];z;z&=z-1)residual[i][ix(z)]^=u[j];
    }
    void dfs(U open){
        ++nodes;
        Bound rules[31];int tf[31];
        for(int i=0;i<31;i++){
            tf[i]=rules[i].make(residual[i],popcount(open&support[i]));
            if(tf[i]<0)return;
        }
        if(!open){record();return;}
        int pick=-1;
        vector<pair<U,U>> best;
        for(U slots=open;slots;slots&=slots-1){
            int j=ix(slots);
            Set dom=nonzero,range=nonzero;
            for(int i=0;i<31;i++)if(tf[i]&&(support[i]>>j&1)&&rules[i].tight){
                dom.meet(rules[i].column());range.meet(rules[i].row);
            }
            vector<pair<U,U>> found;
            // Row 0 of A is invisible. A shorter identity after dropping it
            // would violate the original lower bound of 14.
            for(U a=8;a<512;a+=8){
                if(!(dom.a[a>>6]>>(a&63)&1))continue;
                Set w=range;
                if(open==bit(14)-1)w.meet(anchor[a]);
                for(int i=0;i<31;i++)if(tf[i]&&(support[i]>>j&1)){
                    rules[i].restrict(a,w);if(!w.any())break;
                }
                for(U k=0;k<8;k++)for(B z=w.a[k];z;z&=z-1)found.emplace_back(a,64*k+countr_zero(z));
                if(pick>=0&&found.size()>=best.size())break;
            }
            if(found.empty())return;
            if(pick<0||found.size()<best.size()){pick=j;best=std::move(found);}
        }
        for(auto [a,b]:best){
            u[pick]=a;v[pick]=b;
            update(pick);dfs(open^bit(pick));update(pick);
        }
    }
    void run(const Words& w){
        assert(w.size()==14);words=w;
        U open=bit(14)-1;
        int a=0,b=0;U mask=0;
        for(U f=8;f<512;f+=8)if(!dot(f,80)){
            Matrix m{};
            for(int j=0;j<9;j++)for(int i=0;i<9;i++)if(i%3==j/3&&((f>>(3*(i/3)+j%3))&1))m[j]|=bit(i);
            residual.push_back(m);
            U hits=0;for(int j=0;j<14;j++)if(dot(f,w[j]))hits|=bit(j);
            support.push_back(hits);
            if(popcount(hits)==3)for(int x=1;x<8;x++)for(int y=1;y<8;y++)if(outer(x,y)==f){
                a=x;b=y;mask=hits;
            }
        }
        assert(support.size()==31);
        int i=0;
        for(U t=mask;t;t&=t-1){
            int j=ix(t);u[j]=outer(a,bit(i));v[j]=outer(bit(i),b);i++;
            update(j);open^=bit(j);
        }
        dfs(open);
    }
};
void deletions(Census& c){
    set<Words> originals,shorter;
    // Reconstruct the allowed positions without the producer's ordering convention.
    map<Words,set<U>> marked;
    for(auto& w:c.profiles){
        auto [can,g]=minimal(w);
        originals.insert(can);
        U candidates=~1u;
        for(auto f:c.tests){
            int n=0;
            for(U x:w)n+=f.outside>>((x>>4&30)|(x>>3&1))&1;
            if(n==f.lower)candidates&=~f.outside;
        }
        for(U x:w)if(candidates>>((x>>4&30)|(x>>3&1))&1){
            marked[can].insert(stabilizer[g][x]);
            auto v=w;v.erase(find(v.begin(),v.end(),x));
            shorter.insert(minimal(v).first);
        }
    }
    assert(originals.size()==31&&shorter.size()==82);
    map<Words,Solve14> solved;B nodes=0;int positives=0;
    for(auto& w:shorter){
        auto& z=solved[w];z.run(w);nodes+=z.nodes;positives+=z.solutions>0;
    }
    assert(positives==3);
    for(auto& [v,s]:solved)if(s.solutions){
        cout<<"249 word";for(auto t:v)cout<<" "<<t;
        cout<<" normalized minima "<<s.solutions<<" possible extensions with V-rank at least two "<<s.contacts.size()<<endl;
    }
    int before=0,after=0;
    for(const auto& w:originals){
        int n=0,m=0;Basis<9> a,b;
        for(U x:w)if(marked.at(w).count(x)){
            auto v=w;v.erase(find(v.begin(),v.end(),x));
            auto [y,g]=minimal(v);auto& z=solved.at(y);
            if(z.solutions){n++;a.add(x);}
            if(z.contacts.count(stabilizer[g][x])){m++;b.add(x);}
        }
        before+=n>=a.size+2;after+=m>=b.size+2;
    }
    assert(before==1&&after==0);
    cout<<"249 profiles 31 deletions 82 nodes "<<nodes<<" positive "<<positives<<" sufficient nullity before "<<before<<" after "<<after<<endl;
}
int main(int argc,char**argv){
#ifdef __APPLE__
    assert(!pthread_set_qos_class_self_np(QOS_CLASS_BACKGROUND,0));
#endif
    assert(argc==2);string dir=argv[1];init();ninety();Census c;c.init_table(dir);c.census(0,15);
    cout<<"249 tests "<<c.leaves<<" passes "<<c.passes<<" candidates "<<c.profiles.size()<<endl;
    assert(c.leaves==1787607&&c.passes==80759&&c.profiles.size()==497);
    deletions(c);
    cerr<<"CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
