// Independent enumeration above H without any preliminary tensor exclusion at fifteen slots.
#include "six.hpp"
using namespace m55a;
struct Count{
    L one=0,two=0,three=0,four=0;
    void take(U x,int n){
        if(n>0)one|=flag(x);
        if(n>1)two|=flag(x);
        if(n>2)three|=flag(x);
        if(n>3)four|=flag(x);
    }
    int on(L s)const{return popcount(one&s)+popcount(two&s)+popcount(three&s)+popcount(four&s);}
};
struct Cut{L s;int cap;};
struct Cell{U y,z;int m,a,b;};
struct Family {
    const Above& h;
    const CostTest& test;
    int kind,amt,total;
    U x;
    bool specials;
    vector<Cell> cells;
    vector<Cut> coarse,split;
    vector<Cut> check[33],post[33];
    int n=0,tail[33]{},num[32]{};
    L count0=0,count1=0,full=0,good=0,steps=0;
    set<List17> found;
    
    Family(const Above& hh,const CostTest& t,U q,int many,bool special):
        h(hh),test(t),kind(hh.ids.at(1|flag(q))),amt(many),total(17-many),x(q),specials(special){
        assert(h.room(1|flag(x))>=amt);
        auto room=[&](U y){
            int c=h.room(1|flag(y));
            assert(0<=c&&c<=3);
            if(specials){
                int k=h.ids.at(1|flag(y));
                if(k!=kind&&k!=249)c=min(c,1);
            }
            return c;
        };
        L allowed=0;
        for(U y=1;y<64;y++)if(y<(y^x)){
            U z=y^x;int a=room(y),b=room(z);
            int m=min(h.room(1|flag(x)|flag(y)|flag(z))-amt,a+b);
            assert(m>=0&&m<=4);
            if(!m)continue;
            cells.push_back({y,z,m,a,b});
            if(a)allowed|=flag(y);
            if(b)allowed|=flag(z);
        }
        n=cells.size();assert(n<=31);
        for(auto [s,k]:h.ids){
            int r=cap(k)-6;
            if(in(s,x)){
                r-=amt;assert(r>=0);
                if(r<total){
                    int possible=0;L m=0;
                    for(auto e:cells)if(in(s,e.y)){possible+=e.m;m|=flag(e.y);}
                    if(possible>r)coarse.push_back({m,r});
                }
            }else if(r<total){
                int possible=0;
                for(auto e:cells)possible+=min(e.m,int(in(s,e.y))*e.a+int(in(s,e.z))*e.b);
                if(possible>r)split.push_back({s&allowed,r});
            }
        }
        // Try high-incidence choices early. The order has no effect on admissibility.
        int score[64]{};
        for(auto [s,r]:coarse)
            for(auto e:cells)if(in(s,e.y))score[e.y]+=20-r;
        sort(cells.begin(),cells.end(),[&](Cell a,Cell b){return pair(-score[a.y],a.y)<pair(-score[b.y],b.y);});
        for(int i=n;i--;)tail[i]=tail[i+1]+cells[i].m;
        for(auto [s,r]:coarse){
            int available=0;
            for(int j=n;j>=0;j--){
                // Test when all included cells are assigned, plus useful intermediate shortages.
                
                if(j&&in(s,cells[j-1].y)){
                    if(available==0||j%4==0)check[j].push_back({s,r});
                    available+=cells[j-1].m;
                }

            }
        }
        for(auto& a:check)sort(a.begin(),a.end(),[](Cut i,Cut j){return i.cap<j.cap;});
    }
    void accept(Count p){
        assert(!p.four&&p.on(~L(0))==17);
        full++;
        if(!test.allows(p.one,p.two,p.three))return;
        good++;
        List17 words{};int l=0;
        for(L m=p.one;m;m&=m-1){
            U y=first(m);
            for(int j=p.on(flag(y));j>0;--j)words[l++]=y;
        }
        assert(l==17);
        found.insert(h.canonical(words));
    }
    void lift(int i,Count p){
        for(auto [s,r]:post[i])if(p.on(s)>r)return;
        while(i<n&&!num[i])i++;
        if(i==n){accept(p);return;}
        auto [y,z,m,a,b]=cells[i];
        int v=num[i];
        for(int j=max(0,v-b);j<=min(v,a);j++){
            Count q=p;q.take(y,j);q.take(z,v-j);
            lift(i+1,q);
        }
    }
    void distribute(){
        count1++;
        // Each constraint is tested at its last occupied projected class.
        for(auto& p:post)p.clear();
        for(auto [s,r]:split){
            int possible=0,last=-1;
            for(int i=0;i<n;i++)if(num[i]){
                auto [y,z,m,a,b]=cells[i];
                if(in(s,y)||in(s,z)){
                    possible+=min(num[i],in(s,y)?a:b);
                    last=i;
                }
            }
            if(possible>r){assert(last>=0);post[last+1].push_back({s,r});}
        }
        Count p;p.take(x,amt);
        lift(0,p);
    }
    void walk(int j,int left,Count p){
        steps++;
        if(left<0||left>tail[j])return;
        for(auto [s,r]:check[j])if(p.on(s)>r)return;
        if(!left){
            count0++;
            fill(num+j,num+n,0);
            for(auto [s,r]:coarse)if(p.on(s)>r)return;
            distribute();return;
        }
        if(j==n)return;
        auto e=cells[j];
        for(int z=max(0,left-tail[j+1]);z<=min(left,e.m);++z){
            Count q=p;q.take(e.y,z);num[j]=z;
            walk(j+1,left-z,q);
        }
    }
    void run(){
        cerr<<"start "<<h.id<<" D "<<kind<<" x "<<x<<" copies "<<amt<<" cells "<<n<<" cuts "<<coarse.size()<<" and "<<split.size()<<endl;
        walk(0,total,{});
        cerr<<"result "<<h.id<<" "<<kind<<" "<<x<<" "<<amt<<" "<<steps<<" "<<count0<<" "<<count1<<" "<<full<<" "<<good<<" "<<found.size()<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    readrows(argv[1]);general();
    int id=stoi(argv[3]);Above h(argv[2],id);
    CostTest local(h);
    int selected=stoi(argv[4]);
    set<List17> all;
    L done=0;
    for(U x=1;x<64;x++){
        int k=h.ids.at(1|flag(x)),n=h.room(1|flag(x));
        bool special=(k==252||k==268);
        if(k==249||n<2||in(done,x)||(selected?selected!=k:special))continue;
        for(auto& a:h.group){
            assert(h.ids.at(1|flag(a[x]))==k);done|=flag(a[x]);
        }
        for(int r=2;r<=n;r++){
            Family f(h,local,x,r,special);
            f.run();
            all.insert(f.found.begin(),f.found.end());
        }
    }
    cerr<<"complete "<<id<<" selected "<<selected<<" stabilizer "<<h.gh.size()<<" lists "<<all.size()<<endl;
    for(auto w:all){
        cout<<id;
        for(U y:h.labels(w))cout<<" "<<y;
        cout<<"\n";
    }
    cout.flush();assert(cout);
}
