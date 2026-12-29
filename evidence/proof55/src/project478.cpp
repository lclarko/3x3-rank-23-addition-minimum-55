// Direct projection to lists, no preliminary span or basis exchange filter.
#include "base14.hpp"
#include <unordered_set>
#include "filters19.hpp"
struct Option{U w,row;};
struct Counts{L seeds=0,masks=0,sets=0,small=0,big=0,joint=0,admissible=0;};
struct Hash19{
    size_t operator()(const List19& w)const{
        L x=1;for(auto a:w)x=151*x+a;return x;
    }
};
struct Search{
    const Seven& k;
    vector<array<U,3>> dirs;
    U right[8]{},point[8][128]{},delta[8][512]{};
    Counts numbers[2]{};
    unordered_set<List19,Hash19> raw;
    U hist[128]{};
    explicit Search(const Seven& c):k(c){
        for(U i=1;i<=7;i++)for(U j=i+1;j<=7;j++)for(U z=j+1;z<=7;z++)if(i^j^z)dirs.push_back({i,j,z});
        assert(dirs.size()==28);
        for(U v=1;v<=7;v++){
            for(U j:gl)if(vm(4,tr(j))==v){right[v]=j;break;}
            assert(right[v]);
            for(U u=1;u<=7;u++)delta[v][outer(u,v)]=u;
            for(U w=0;w<128;w++){
                U y=mul(mul(84,w&63),right[v]);
                assert(!(y&7));point[v][w]=k.K.encode(y+((w&64)?4:0));
            }
            assert(k.type[point[v][4]]==(v<4?411:413));
        }
    }
    bool insert(U w){
        assert(w&&w<128);
        return ++hist[w]==1||(hist[w]==2&&(cap(k.type[w])>=6));
    }
    void record(List19& w){
        auto sorted=w;
        sort(sorted.begin(),sorted.end());
        raw.insert(sorted);
    }
    void generate(const Terms& a,U m,U low,U high,const vector<Extra>& elems){
        auto& count=numbers[high!=0];count.seeds++;
        U s1=tr(low),s2=tr(high);
        Basis G;G.add(s1);G.add(s2);
        auto g=residual(a,4,m);
        assert(m55a::rank(g)==G.rank()&&G.rank()==1+bool(high));
        for(U z:g)assert(!G.rem(z));
        for(U c=1;c<=7;c++){
            U eq[6][9]{};
            for(int i=0;i<14;i++){
                auto [u,v,w]=a[i];
                U y=v;
                for(int j=0;j<3;j++)if(v&bit(3*j+first(c)))y^=c<<(3*j);
                for(U x=u;x;x&=x-1)for(U z=y;z;z&=z-1)eq[first(x)][first(z)]|=bit(i);
            }
            Affine K;
            for(auto& row:eq)for(U q:row)assert(K.eq(q,0));
            K.each(14,[&](U b){
                count.masks++;
                List19 base{};
                U P=point[c][4];
                base[17]=base[18]=P;
                fill_n(hist,128,0);hist[P]=2;
                bool pass=true;
                for(int i=0;i<14;i++){
                    base[i]=point[c][a[i][2]|(((m>>i)&1)<<2)|(((b>>i)&1)<<6)];
                    if(!insert(base[i]))pass=false;
                }
                vector<Option> sets[8];
                auto add=[&](U dir,U label,U z){
                    if(!high||!G.rem(z))sets[dir].push_back({point[c][label],z});
                };
                for(U d=1;d<=7;d++){
                    add(d,64,0);
                    add(d,68,outer(d,c));
                }
                for(auto [t,v,w]:elems){
                    U u=0,r=0;
                    for(U x=t&b;x;x&=x-1)u^=a[first(x)][1];
                    for(U x=t&m;x;x&=x-1)r^=a[first(x)][1];
                    for(U e=0;e<=1;e++)if(U d=delta[c][u^(e?v:0)]){
                        add(d,w|(e<<6),r);
                        add(d,w|4|(e<<6),r^v);
                    }
                }
                for(auto [i,j,z]:dirs){
                    for(auto p:sets[i])for(auto q:sets[j])for(auto r:sets[z]){
                        ++count.sets;
                        if(!high){
                            Basis test=G;
                            test.add(p.row);test.add(q.row);test.add(r.row);
                            if(test.rank()<2){++count.small;continue;}
                            if(test.rank()>2){++count.big;continue;}
                        }
                        count.joint++;
                        if(!pass)continue;
                        bool a0=insert(p.w),a1=insert(q.w),a2=insert(r.w);
                        if(a0&&a1&&a2){
                            count.admissible++;
                            base[14]=p.w;base[15]=q.w;base[16]=r.w;record(base);
                        }
                        hist[p.w]--;hist[q.w]--;hist[r.w]--;
                    }
                }
            });
        }
    }
    void finish(string path){
        for(auto x:numbers){
            cout<<"seeds "<<x.seeds<<" b "<<x.masks<<" independent "<<x.sets<<" small "<<x.small<<" high "<<x.big<<" joint "<<x.joint<<" type "<<x.admissible<<endl;
        }
        cout<<"raw "<<raw.size()<<endl;
        Local local(k);set<List19> collected;L hit=0;
        for(auto& w:raw)if(local.ok(w)){
            hit++;
            collected.insert(k.least(w));
        }
        ofstream out(path);assert(out);U capped=0;
        for(auto& w:collected){
            bool ok=true;
            for(auto& [s,b]:k.spaces){
                int n=4;
                for(auto x:w)n+=s.test(x);
                if(n>cap(b)){ok=false;break;}
            }
            if(!ok)continue;
            capped++;
            out<<478;
            for(U x:w)out<<" "<<k.K.lift(x);
            out<<"\n";
        }
        out.close();assert(out);
        cout<<"slot "<<hit<<" unique "<<collected.size()<<" capped "<<capped<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==5);readrows(argv[1]);general();
    Seven k(argv[2],478);Search s(k);
    ifstream input(argv[3]);assert(input);string line;
    int n=0,prev=-1;vector<Extra> more;Terms old;
    while(getline(input,line)){
        istringstream row(line);
        U chart,m,r,l;int id;
        assert(row>>chart>>id>>m>>r>>l&&id>=0&&m<bit(14)&&r>0&&r<512&&l<512);
        auto a=readTerms(row,14);
        for(auto& [u,v,w]:a){assert(u<64&&w<32);v=tr(v);w=(w&3)|((w&28)<<1);}
        if(prev!=id){more=extras(a);old=a;prev=id;}else assert(old==a);
        s.generate(a,m,r,l,more);
        if(++n%10000==0)cerr<<"through "<<n<<" raw "<<s.raw.size()<<endl;
    }
    assert(input.eof()&&n==87222);s.finish(argv[4]);
}
