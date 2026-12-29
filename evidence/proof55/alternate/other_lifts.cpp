// Check both pure routes independently from the reverse tree's inputs and actual seeds.
#include "independent.hpp"
#include <ctime>
using namespace std;
using namespace checkgeom;
using W19=Bundle<19>;
using W23=array<P,23>;
struct Hash{
    size_t operator()(const W19& z)const{
        L h=0;for(U x:z)h=h*157+x;return size_t(h);
    }
};
static U F[8][8],dir[512],inner[512],beyond[256][256];
static void init(){
    for(U c=1;c<8;c++)for(U x=1;x<8;x++){
        U v=plane(c,x);
        assert(!dir[v]);dir[v]=c;inner[v]=x;F[c][x]=v;
    }
    // Possible third independent directions for each pair of direction sets.
    for(int i=0;i<256;i+=2)for(int j=0;j<256;j+=2){
        U z=0;
        for(U a=i;a;a=remove(a))for(U b=j;b;b=remove(b)){
            U x=group(a),y=group(b);if(x==y)continue;
            z|=254u&~(bit(x)|bit(y)|bit(x^y));
        }
        beyond[i][j]=z;
    }
}
inline U embed(U r){return (r&3)|((r&28)<<1);}
inline L times(U x,U y){
    L a=0;for(;x;x=remove(x))a|=L(y)<<(9*group(x));
    return a;
}
struct Span2{
    U i=0,j=0;
    bool has(U t)const{return !t||t==i||t==j||t==(i^j);}
    bool put(U t){
        if(has(t))return true;
        if(!i)i=t;else if(!j)j=t;else return false;
        return true;
    }
};
struct Extra{U r,v,mask;};
struct Plain{U u,v,r;bool operator==(const Plain&)const=default;};
using Start=array<Plain,14>;
struct Base{
    Start a{};
    vector<Extra> extras;
    vector<pair<U,U>> admitted;
    U sum0[128]{},sum1[128]{};
    U sum(U t)const{return sum0[t&127]^sum1[t>>7];}
    void elementary(){
        // Try all 31 by 511 elementary points by actual span membership.
        L piv[45]{},residue[45]{};
        constexpr L low=(L(1)<<45)-1;
        for(int j=0;j<14;j++){
            L z=times(a[j].r,a[j].v)|(L(1)<<(45+j));
            while(z&low){
                int l=countr_zero(z);
                if(!piv[l]){piv[l]=z;break;}
                z^=piv[l];
            }
            assert(z&low);
        }
        for(int j=44;j>=0;--j){
            L t=L(1)<<j;
            if(piv[j]){
                t^=piv[j];L high=t&~low;
                for(t&=low;t;t&=t-1)high^=residue[countr_zero(t)];
                t=high;
            }
            residue[j]=t;
        }
        extras.clear();
        for(U w=1;w<32;w++){
            L col[9]{},q[512]{};
            for(int k=0;k<9;k++)for(U x=w;x;x=remove(x))col[k]^=residue[9*group(x)+k];
            for(U v=1;v<512;v++){
                L z=q[v]=q[remove(v)]^col[group(v)];
                if(z&low)continue;
                U m=U(z>>45);assert(m);
                L actual=0;for(U x=m;x;x=remove(x)){
                    auto [u,b,r]=a[group(x)];actual^=times(r,b);
                }
                assert(actual==times(w,v));extras.push_back({w,v,m});
            }
        }
        assert(extras.size()>=14);
    }
    void bits(){
        // All 2^14 subsets. Their three 18-bit column maps must be zero or identical.
        L v[14]{};
        for(int i=0;i<14;i++)for(int j=0;j<3;j++)for(U p=a[i].u;p;p=remove(p))
            v[i]|=L((a[i].v>>(3*j))&7)<<(18*j+3*group(p));
        L x[128]{},y[128]{};
        for(int i=1;i<128;i++){
            x[i]=x[remove(i)]^v[group(i)];y[i]=y[remove(i)]^v[group(i)+7];
            sum0[i]=sum0[remove(i)]^a[group(i)].v;
            sum1[i]=sum1[remove(i)]^a[7+group(i)].v;
        }
        admitted.clear();
        for(U i=0;i<128;i++)for(U j=0;j<128;j++){
            L t=x[i]^y[j];U all=0,c=0;bool good=true;
            for(int l=0;l<3;l++,t>>=18){
                U r=t&262143;if(!r)continue;
                if(all&&all!=r){good=false;break;}
                all=r;c|=bit(l);
            }
            if(!good)continue;
            if(c)admitted.emplace_back(c,i+(j<<7));
            else for(c=1;c<8;c++)admitted.emplace_back(c,i+(j<<7));
        }
    }
    void build(const Start& input){a=input;elementary();bits();}
    Span2 correction(U m,U g[7])const{
        Span2 span;
        for(int i=0;i<6;i++)g[i]=i<3?bit(6+i):0;
        for(U z=m;z;z=remove(z)){
            auto [u,v,r]=a[group(z)];
            for(U y=u;y;y=remove(y))g[group(y)]^=v;
        }
        for(int i=0;i<6;i++)assert(span.put(g[i]));
        return span;
    }
};
struct Life{
    const Space& k;
    unordered_map<W19,U,Hash> pure,axis;
    U origin=0;
    map<W23,U> axis3;
    set<W23> three;
    U image[8][128]{},twice[128]{};
    L bases=0,seeds=0,one=0,masks=0,options=0,passing=0,rankgrowth=0;
    L deleted=0,joined=0,support=0,hMasks=0,pairwise=0,exact=0;
    Base b;
    U g[7]{};
    explicit Life(const Space& s):k(s){
        for(U c=1;c<=7;c++){
            vector<U> plane0;
            for(U r=1;r<8;r++)if(!dot(c,r))plane0.push_back(r<<6);
            assert(plane0.size()==3);plane0.pop_back();
            auto morph=k.morphism(plane0);
            for(int w=1;w<128;w++){
                U lift=U(w&63)|((w&64)?(64*(c&-c)):0);
                U x=k.base[act(morph,lift)];assert(x);
                image[c][w]=x;
            }
            assert(k.type(image[c][4])==(c<4?411:413));
        }
        for(int w=1;w<128;w++)twice[w]=k.tab.capacity[k.type(w)]==6;
    }
    struct Choice{U label,z,row;};
    void lifts(U m,const Span2& G){
        vector<Choice> P;vector<U> kinds;
        for(auto [c,e]:b.admitted){
            masks++;
            P.clear();kinds.clear();
            auto addChoice=[&](U w,U z,U row){
                if(G.j&&!G.has(row))return;
                P.push_back({image[c][w],z,row});
                if(!G.j&&!G.has(row))kinds.push_back(min(row,row^G.i));
            };
            for(U z=1;z<8;z++){
                addChoice(64,z,0);addChoice(68,z,F[c][z]);
            }
            for(auto [w,v,t]:b.extras){
                U r=b.sum(m&t),a=b.sum(e&t);
                for(U h:{0u,1u}){
                    U y=a^(h?v:0);if(dir[y]!=c)continue;
                    addChoice(embed(w)+64*h,inner[y],r);
                    addChoice(embed(w)+64*h+4,inner[y],r^v);
                }
            }
            if(G.j)kinds.push_back(0);
            else{
                sort(kinds.begin(),kinds.end());kinds.erase(unique(kinds.begin(),kinds.end()),kinds.end());
            }
            W19 list{};U count[128]{};bool ok=true;
            auto put=[&](int j,U v){list[j]=Q(v);if(++count[v]>1+twice[v])ok=false;};
            put(17,image[c][4]);put(18,image[c][4]);
            for(int i=0;i<14;i++){
                U w=embed(b.a[i].r)|(((m>>i)&1)<<2)|(((e>>i)&1)<<6);
                put(i,image[c][w]);
            }
            if(!ok)continue;
            for(U h:kinds){
                U regular[128]{},newdir[128]{},at[128]{},n=0;
                for(auto [w,z,v]:P){
                    if(!G.j&&!G.has(v)&&min(v,v^G.i)!=h)continue;
                    if(!(regular[w]|newdir[w]))at[n++]=w;
                    if(G.has(v))regular[w]|=bit(z);else newdir[w]|=bit(z);
                }
                // Select labels first. Permit repeats. A tiny lookup table tests independent directions.
                U pool[128]{};
                for(U i=0;i<n;i++)pool[at[i]]=regular[at[i]]|newdir[at[i]];
                for(U i=0;i<n;i++){
                    U x=at[i];list[14]=x;if(++count[x]>1+twice[x]){--count[x];continue;}
                    for(U j=i;j<n;j++){
                        U y=at[j];list[15]=y;if(++count[y]>1+twice[y]){--count[y];continue;}
                        U open=beyond[pool[x]][pool[y]];
                        if(open)for(U l=j;l<n;l++){
                            U z=at[l];if(count[z]>=1+twice[z])continue;
                            options++;
                            if(!(open&pool[z]))continue;
                            if(!G.j){
                                if(!((open&newdir[z])||(beyond[pool[x]][pool[z]]&newdir[y])||
                                    (beyond[pool[y]][pool[z]]&newdir[x])))continue;
                                rankgrowth++;
                            }
                            list[16]=z;passing++;
                            W19 row=list;sort(row.begin(),row.end());pure[row]|=origin;
                        }
                        --count[y];
                    }
                    --count[x];
                }
            }
        }
    }
    struct Cell{U a,v,w;};
    using Frame=array<Cell,17>;
    using Block=array<U,7>;
    static U eval(U alpha,U v){
        return dot(alpha,v)+2*dot(alpha,v>>3)+4*dot(alpha,v>>6);
    }
    ofstream allFour;
    void transfer(const Frame& t,U X,const W23& w,U i,U j,U l){
        // Reverse the graph substitution for the 17 exterior terms. The three output
        // pairs inside the pure axis are fixed up to rebasing by their scalar residuals.
        U row[3][9]{},f[3]={i,j,l};
        auto write=[&](U word,U u,U v){
            U z=0;for(;v;v=remove(v))z|=bit(group(v)/3+3*(group(v)%3));
            allFour<<" "<<word<<" "<<u<<" "<<z;
        };
        allFour<<pairwise-1;
        for(int h=0;h<3;h++)for(int a=0;a<3;a++)row[h][6+a]=F[f[h]][bit(a)];
        for(int h=0;h<17;h++){
            U u=(t[h].a&63)^((t[h].a&64)?X:0),v=t[h].v;
            write(w[h],u,v);
            for(int r=0;r<3;r++)if(dot(w[h]>>6,f[r]))
                for(U x=u;x;x=remove(x))row[r][group(x)]^=v;
        }
        for(int h=0;h<3;h++){
            Span2 span;for(auto x:row[h])assert(span.put(x));
            assert(span.i&&span.j);U a=0,b0=0;
            for(int r=0;r<9;r++){
                U x=row[h][r];
                if(x==span.i||x==(span.i^span.j))a|=bit(r);
                if(x==span.j||x==(span.i^span.j))b0|=bit(r);
            }
            write(w[17+2*h],a,span.i);write(w[18+2*h],b0,span.j);
        }
        allFour<<char(10);
    }
    void axisMasks(const Frame& t){
        U ok=0;
        for(U a=1;a<=7;a++){
            // V restrictions on the slots detecting sigma must separate every nonzero s.
            U test=0;
            for(auto [u,v,w]:t)if(u&64){
                U image0=eval(a,v);
                for(U s=1;s<=7;s++)if(dot(s,image0))test|=bit(s);
            }
            if(test==254)ok|=bit(a);
        }
        if(!ok)return;
        support++;
        map<U,array<vector<U>,8>> bank;
        // Directly test all 131,072 label masks using two subset tables.
        Block low[256]{},high[512]{};
        auto fill=[&](Block *p,U n,int offset){
            for(U i=1;i<n;i++){
                auto term=t[group(i)+offset];
                for(int j=0;j<7;j++)p[i][j]=p[remove(i)][j]^((term.a&bit(j))?term.v:0);
            }
        };
        fill(low,256,0);fill(high,512,8);
        for(U p=0;p<256;p++)for(U q=0;q<512;q++){
            U v=low[p][6]^high[q][6],f=dir[v];
            if(!f)continue;
            U allowed=0;
            for(U a=ok;a;a=remove(a))if(dot(group(a),inner[v]))allowed|=a&-a;
            if(!allowed)continue;
            U yy[6];bool possible=true;
            for(int j=0;j<6;j++){
                U y=low[p][j]^high[q][j];
                if(y&&dir[y]!=f){possible=false;break;}
                yy[j]=inner[y];
            }
            if(!possible)continue;
            U m=p+(q<<8);W19 w{};
            for(int j=0;j<17;j++)w[j]=Q(image[f][t[j].w+64*((m>>j)&1)]);
            w[17]=w[18]=Q(image[f][64]);sort(w.begin(),w.end());axis[w]|=origin;
            for(U a=allowed;a;a=remove(a)){
                U n=group(a),X=n<<6;
                for(int j=0;j<6;j++)X|=dot(n,yy[j])<<j;
                bank[X][f].push_back(m);hMasks++;
            }
        }
        for(auto& [X,row]:bank){
            for(U i=1;i<8;i++)for(U j=i+1;j<8;j++)for(U l=j+1;l<8;l++)if(i^j^l){
                U r[8]{};
                for(U z=1;z<8;z++)r[dot(z,i)+2*dot(z,j)+4*dot(z,l)]=z<<6;
                for(U a:row[i])for(U d:row[j])for(U c:row[l]){
                    W23 y{};pairwise++;
                    for(U h=0;h<17;h++)
                        y[h]=t[h].w+r[((a>>h)&1)+2*((d>>h)&1)+4*((c>>h)&1)];
                    for(int m=0;m<3;m++)y[17+2*m]=y[18+2*m]=r[bit(m)];
                    auto ordered=y;sort(y.begin(),y.end());
                    int count=1;for(int n=1;n<23;n++)count+=y[n]!=y[n-1];
                    if(count==20){three.insert(y);axis3[y]|=origin;exact++;}
                    else{assert(count==19);transfer(t,X,ordered,i,j,l);}
                }
            }
        }
    }
    void axisWalk(U m,const Span2& G){
        Frame t{};
        for(auto [w,v,s]:b.extras){
            ++deleted;
            for(int i=0;i<14;i++){
                auto [a,y,r]=b.a[i];
                t[i]={a|(s>>i&1)<<6,y,embed(r)|((m>>i&1)<<2)};
            }
            for(U p=0;p<=1;p++){
                t[14]={64,v,embed(w)|(p<<2)};
                g[6]=b.sum(m&s)^(p?v:0);
                Span2 now=G;if(!now.put(g[6])||!now.j)continue;
                ++joined;
                // No preliminary rank support screen. Recover all three P-pair bases.
                U h[3]={now.i,now.j,now.i^now.j};
                for(int omit=0;omit<3;omit++){
                    U j=h[(omit+1)%3],l=h[(omit+2)%3];
                    U a=0,c=0;
                    for(int r=0;r<7;r++){
                        if(g[r]==j||g[r]==(j^l))a|=bit(r);
                        if(g[r]==l||g[r]==(j^l))c|=bit(r);
                    }
                    t[15]={a,j,4};t[16]={c,l,4};
                    axisMasks(t);
                }
            }
        }
    }
    void scan(string path){
        ifstream in(path);assert(in);int chart;U m,d;
        while(in>>chart>>m>>d){
            assert(chart>=0&&chart<58&&m<bit(14)&&(d==1||d==2));
            Start a{};
            for(auto& t:a)assert(in>>t.u>>t.v>>t.r&&t.u&&t.v&&t.r&&t.u<64&&t.v<512&&t.r<32);
            if(a!=b.a){b.build(a);bases++;}
            ++seeds;
            Span2 G=b.correction(m,g);
            assert(G.i&&1+U(bool(G.j))==d);
            one+=!G.j;origin=G.j?2:1;
            lifts(m,G);axisWalk(m,G);
        }
        assert(in.eof());
        cerr<<path<<" "<<seeds<<" "<<pure.size()<<" "<<axis.size()<<" "<<three.size()<<" time "
            <<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    void finish(string dir){
        map<W19,U> pureFlags,axisFlags;
        cout<<"bases "<<bases<<" masks "<<masks<<" rank1 "<<one<<" seeds "<<seeds<<" choices "<<options
            <<" joint "<<passing<<" with growth "<<rankgrowth<<endl;
        cout<<"deleted "<<deleted<<" rank2 "<<joined<<" support "<<support<<" h "<<hMasks<<" joined "<<pairwise
            <<" exact "<<exact<<" distinct "<<three.size()<<endl;
        cout<<"raw axis "<<axis.size()<<" pure "<<pure.size()<<endl;
        assert(one==15&&seeds==87222&&masks==5605738&&deleted==1565514);
        assert(rankgrowth>0&&support==3643&&hMasks==127012&&pairwise==39376&&exact==18264);
        ifstream f(dir+"/axis3.tsv");assert(f);
        for(string line;getline(f,line);){
            istringstream row(line);
            W23 w;for(auto& x:w)assert(row>>x&&x>0&&x<512);
            row>>ws;assert(row.eof()&&three.erase(w));
        }
        assert(f.eof()&&three.empty());
        set<W19> component;
        for(auto& [w,mode]:axis){auto c=k.least(w);axisFlags[c]|=mode;component.insert(c);}
        cout<<"axis19 "<<component.size()<<endl;
        ifstream g0(dir+"/axis19.tsv");assert(g0);
        for(string line;getline(g0,line);){
            istringstream row(line);W19 w{};
            for(auto& x:w){
                U v;assert(row>>v&&v&&v<512&&k.full[k.base[v]]==v);x=Q(k.base[v]);
            }
            row>>ws;assert(row.eof()&&component.erase(w));
        }
        assert(g0.eof()&&component.empty());
        // Exhaust the orbit of one remaining list, deleting every other image encountered.
        while(!pure.empty()){
            auto w=pure.begin()->first;U tags=0;
            W19 best=w;
            for(auto& p:k.groupMaps){
                W19 z{};for(int j=0;j<19;j++)z[j]=p[w[j]];
                sort(z.begin(),z.end());
                if(z<best)best=z;
                if(auto it=pure.find(z);it!=pure.end()){tags|=it->second;pure.erase(it);}
            }
            assert(tags&&pureFlags.emplace(best,tags).second);
            assert(component.insert(best).second&&!pure.contains(w));
        }
        cout<<"all pure orbits "<<component.size()<<endl;
        set<W19> capped;
        for(auto& w:component)if(k.passes(w))capped.insert(w);
        auto reference=k.read<19>(dir+"/pure.tsv");
        cout<<"capped pure "<<capped.size()<<" primary "<<reference.size()<<endl;
        assert(capped==reference);
        L a[4]{},b0[4]{},c[4]{},d[4]{};
        for(auto& item:pureFlags)a[item.second]++;
        for(auto& w:capped)b0[pureFlags.at(w)]++;
        for(auto& item:axisFlags)c[item.second]++;
        for(auto& item:axis3)d[item.second]++;
        for(int i=1;i<=3;i++)cout<<"seed origin "<<i<<" pure "<<a[i]<<" capped "<<b0[i]
            <<" axis19 "<<c[i]<<" axis3 "<<d[i]<<endl;
        ifstream unionFile(dir+"/all19.tsv");assert(unionFile);
        L only=0,joinedRows=0;
        for(string line;getline(unionFile,line);){
            istringstream row(line);int label,mode,source;assert(row>>label>>mode>>source);
            if(label!=478||!(source&12))continue;
            W19 v;for(auto& y:v){U t;assert(row>>t&&t<512&&t&&k.full[k.base[t]]==t);y=Q(k.base[t]);}
            U flags=0;
            if(source&4)flags|=pureFlags.at(v);
            if(source&8)flags|=axisFlags.at(v);
            if(flags==1){++joinedRows;if(!(source&3))++only;}
        }
        cout<<"rank-one only before alternative routes "<<joinedRows<<" after all routes "<<only<<endl;
        assert(unionFile.eof());
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    string dir=argv[1],inputs=argv[2];init();
    Atlas t(dir);Space k(t,478,dir);Life job(k);job.allFour.open(argv[3]);assert(job.allFour);
    for(int a:{0,1,4,5,8,9,30})job.scan(inputs+"/"+to_string(a)+"-seeds.tsv");
    job.allFour.close();assert(job.allFour);job.finish(dir);
}
