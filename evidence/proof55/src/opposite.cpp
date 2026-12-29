// Second projection solver. Column storage, opposite variable order and different symmetry choices.
// Use the independent low-pivot rank implementation employed for the early deletion check.
#include "bound14.hpp"
#include <sstream>
#include <tuple>
using Words=array<U,19>;
using Sum=array<Matrix,19>;
using Record=pair<U,Sum>;
static Matrix target[512];
static U indexOf[512];
static void build(){
    init();
    for(int j=0;j<(int)actions.size();j++){
        U m=actions[j].a[273];indexOf[m]=j;
        assert(actions[j].b[m]==273);
    }
    for(U y=1;y<512;y++)for(U t=y;t;t^=low(t)){
        U i=ix(t)/3,j=ix(t)%3;
        for(int k=0;k<3;k++)target[y][3*k+j]|=bit(3*i+k);
    }
}
static inline U msb(U w){assert(w);return bit_width(w)-1;}
struct Stats{B questions=0,nodes=0,leaves=0,kept=0,raw=0,distinct=0,slow=0;};
struct Domain{
    int id,n,size,functions;
    Words basis{};
    Matrix res[128]{};
    U tests[128]{},ext[8]{},all=0,freeze=0,touch[128]{};
    Words labels{},groups{},u{},v{};
    Stats s;
    set<Record> answers;
    Domain(const string& path,int type):id(type){
        ifstream f(path);string line;assert(f&&0<=id&&id<496);
        for(int i=0;i<=id;i++)assert(getline(f,line));
        istringstream row(line);int index,cap,lb;
        assert(row>>index>>cap>>size&&index==id);
        assert((size==3&&cap==6)||(size==2&&(cap==4||type==478)));
        for(int j=0;j<size;j++)assert(row>>basis[j]);
        assert(row>>lb);row>>ws;assert(row.eof());
        n=23-2*size;all=bit(n)-1;
        assert(type==478?lb==18:lb==n);
        // Use all direct coordinate weights. Take the largest extension in each fibre.
        functions=0;
        for(U h=1;h<512;h++){
            int pattern=0;for(int j=0;j<size;j++)pattern+=dot(h,basis[j])<<j;
            if(pattern)ext[pattern]=h;
            else tests[functions++]=h;
        }
        assert(functions+1==int(bit(9-size)));
        for(U i=1;i<bit(size);i++)assert(ext[i]);
    }
    U probes()const{
        U f=bit(bit(size))-2;
        for(int side=0;side<2;side++)for(U a=1;a<=7;a++){
            U good=0;
            for(U z=7;z&&good!=f;z--){
                U query=side?outer(z,a):outer(a,z);
                U subset=0;
                for(int j=0;j<n;j++)if(dot(query,side?v[j]:u[j]))subset|=groups[j];
                Span range;
                for(U t=subset;t;t^=low(t))range.enter(side?u[ix(t)]:v[ix(t)]);
                for(U r=f&~good;r;r^=low(r)){
                    auto& mat=target[ext[ix(r)]];
                    U x=0;
                    if(side){
                        for(U y=query;y;y^=low(y))x^=mat[ix(y)];
                    }else{
                        for(int h=0;h<9;h++)x+=dot(mat[h],query)<<h;
                    }
                    if(range.has(x))good|=low(r);
                }
            }
            if(!good)return 0;
            f=good;
        }
        return f;
    }
    // Equal-label basis changes cancel in their sum. Normalize the inner action
    // by the first independent three rows on singleton U, or all 168 if needed.
    Sum form(int g)const{
        Sum z{};int m=0;
        for(int j=0;j<n;j++){
            if(j&&labels[j-1]!=labels[j])m++;
            U a=actions[g].a[u[j]],b=actions[g].b[v[j]];
            for(;b;b^=low(b))z[m][ix(b)]^=a;
        }
        return z;
    }
    Record normalize(U f){
        Span h;U g=0,k=0;
        for(int j=0;j<n;j++)if(groups[j]==bit(j))for(int t=0;t<9;t+=3){
            U a=u[j]>>t&7;
            if(h.enter(a)){
                g|=a<<k;k+=3;
                if(k==9){
                    int inv=indexOf[actions[indexOf[g]].b[273]];
                    assert(actions[inv].a[g]==273);return {f,form(inv)};
                }
            }
        }
        s.slow++;
        auto best=form(0);
        for(int i=1;i<168;i++)best=min(best,form(i));
        return {f,best};
    }
    void leaf(){
        s.leaves++;
        for(int h=0;h<functions;h++)for(auto x:res[h])assert(!x);
        for(int i=1;i<n;i++)if(labels[i-1]==labels[i]){
            Span a,b;
            for(U t=groups[i];t;t^=low(t))if(!a.enter(u[ix(t)])||!b.enter(v[ix(t)])){
                assert(id==478);return;
            }
        }
        U f=probes();
        if(f){s.kept++;answers.insert(normalize(f));}
    }
    void update(int j){
        for(int k=0;k<functions;k++)if(touch[k]&bit(j))
            for(U m=v[j];m;m^=low(m))res[k][ix(m)]^=u[j];
    }
    bool order(int j,U x)const{
        for(U t=groups[j]&~freeze;t;t^=low(t)){
            int i=ix(t);if(!u[i])continue;
            U a=x,b=u[i];
            if(i<j)swap(a,b);
            if(a<b||msb(a)==msb(b)||(a&bit(msb(b))))return false;
        }
        return true;
    }
    struct Pair{U x;Set y;};
    void branch(U open){
        s.nodes++;
        if(!open){leaf();return;}
        Bound rules[128];int applicable[19][64];int count[19]{};
        Set us[19],vs[19];
        for(U t=open;t;t^=low(t))us[ix(t)]=vs[ix(t)]=nonzero;
        for(int h=functions;h--;){
            U slots=open&touch[h];
            int b=rules[h].make(res[h],popcount(slots));
            if(b<0)return;
            if(!b)continue;
            bool exact=rules[h].tight;Set allowed;
            if(exact)allowed=rules[h].column();
            for(U t=slots;t;t^=low(t)){
                int j=ix(t);assert(count[j]<64);
                applicable[j][count[j]++]=h;
                if(exact){
                    us[j].meet(allowed);vs[j].meet(rules[h].row);
                    if(!us[j].any()||!vs[j].any())return;
                }
            }
        }
        pair<U,int> priority[19];int m=0;
        for(int j=0;j<n;j++)if(open&bit(j))priority[m++]={us[j].size()*vs[j].size(),-j};
        sort(priority,priority+m);
        int pos=-1;U best=bit(19);
        vector<Pair> saved;
        for(int r=0;r<m;r++){
            int j=-priority[r].second;U total=0;vector<Pair> found;
            for(int t=0;t<8&&total<best;t++)for(B m=us[j].a[t];m&&total<best;m&=m-1){
                U x=64*t+countr_zero(m);
                if(open!=all&&!order(j,x))continue;
                Set y=vs[j];
                if(open==all)y.meet(anchor[x]);
                for(int i=0;i<count[j]&&y.any();i++)rules[applicable[j][i]].restrict(x,y);
                if(y.any()){found.push_back({x,y});total+=y.size();}
            }
            if(!total)return;
            if(total<best){pos=j;best=total;saved.swap(found);}
        }
        assert(pos>=0);if(open==all)freeze=bit(pos);
        U tried=0;
        for(const auto& q:saved)for(U a=0;a<8;a++)for(B y=q.y.a[a];y;y&=y-1){
            u[pos]=q.x;v[pos]=64*a+countr_zero(y);tried++;
            update(pos);branch(open^bit(pos));update(pos);u[pos]=v[pos]=0;
        }
        assert(tried==best);
    }
    void solve(){
        s.questions++;answers.clear();u={};v={};groups={};freeze=0;
        int pin=-1;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(labels[i]==labels[j])groups[i]|=bit(j);
        for(int i=0;i<functions;i++){
            res[i]=target[tests[i]];touch[i]=0;
            for(int j=0;j<n;j++)if(dot(labels[j],tests[i]))touch[i]|=bit(j);
            int r=rank3(tests[i]);
            assert(3*r<=popcount(touch[i]));
            if(r==1&&popcount(touch[i])==3)pin=i;
        }
        if(pin!=-1){
            U label=tests[pin],a=0,b=0;
            for(U i=1;i<8;i++)for(U j=1;j<8;j++)if(outer(i,j)==label){a=i;b=j;}
            assert(a&&b);freeze=touch[pin];int q=2;
            for(U f=freeze;f;f^=low(f)){
                int j=ix(f);
                u[j]=outer(a,bit(q));v[j]=outer(bit(q),b);q--;
                update(j);
            }
            assert(q==-1);
        }
        branch(all^freeze);s.distinct+=answers.size();
    }
};
struct Compare{
    ifstream ref;
    int key=-1,type;
    string terms;
    explicit Compare(const string& p):ref(p){assert(ref);read();}
    void read(){
        string line;
        if(!getline(ref,line)){assert(ref.eof());key=-1;return;}
        istringstream f(line);assert(f>>type>>key&&key>=0);assert(getline(f,terms));
    }
    void verify(Domain& q,int idx){
        set<Record> seen;
        while(key==idx){
            assert(type==q.id);
            istringstream f(terms);
            U mask;assert(f>>mask&&mask>0);
            for(int j=0;j<q.n;j++){
                U w;assert(f>>q.u[j]>>q.v[j]>>w&&w==q.labels[j]&&q.u[j]&&q.u[j]<512&&q.v[j]&&q.v[j]<512);
            }
            f>>ws;assert(f.eof()&&q.probes()==mask);
            q.s.raw++;seen.insert(q.normalize(mask));read();
        }
        if(seen!=q.answers){
            cerr<<"mismatch type "<<q.id<<" key "<<idx<<" primary "<<seen.size()<<" opposite "<<q.answers.size()<<endl;
            exit(4);
        }
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    build();
    Domain q(argv[1],stoi(argv[2]));
    ifstream cases(argv[3]);assert(cases);
    Compare chk(argv[4]);int key=0;
    string line;
    while(getline(cases,line)){
        istringstream f(line);int type,mode,routes;
        assert(f>>type&&type==q.id);
        if(q.n==19)assert(f>>mode>>routes&&(mode==2||mode==3)&&routes>0&&routes<16);
        for(int j=0;j<q.n;j++)assert(f>>q.labels[j]&&q.labels[j]&&q.labels[j]<512);
        f>>ws;assert(f.eof()&&is_sorted(q.labels.begin(),q.labels.begin()+q.n));
        auto before=q.s;
        q.solve();
        chk.verify(q,key);
        auto s=q.s;
        cout<<q.id<<" "<<key<<" "<<s.nodes-before.nodes<<" "<<s.leaves-before.leaves<<" "<<s.kept-before.kept<<" "<<s.raw-before.raw<<" "<<q.answers.size()<<"\n";
        if(++key%500==0)cerr<<key<<" questions "<<s.nodes<<" nodes CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    cout.flush();assert(cases.eof()&&key&&chk.key<0&&cout);
    Stats s=q.s;
    cerr<<"total "<<s.questions<<" "<<s.nodes<<" "<<s.leaves<<" "<<s.kept<<" "<<s.raw<<" "<<s.distinct<<" "<<s.slow<<endl;
}
