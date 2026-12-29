#include "filters19.hpp"
struct Cut{U mask,bits;int room;};
struct Trial{
    int h;U f;List17 w;
    bool operator<(const Trial& b)const{return tie(h,f,w)<tie(b.h,b.f,b.w);}
};
struct Cases{
    const Seven& k;Local local;
    set<List19> out;
    L sources=0,eligible=0,splits=0,capacity=0,necessary=0;
    explicit Cases(const Seven& s):k(s),local(s){}
    void generate(const Trial& t,Act g){
        sources++;
        int j=first(t.f);
        U x=k.K.encode(g.w(orig[t.h].v[j]));assert(x&&int(k.type[x])==t.h);
        List19 w{};w[17]=w[18]=x;
        for(int i=0;i<17;i++){
            w[i]=k.K.encode(g.w(t.w[i]));
            assert(w[i]&&w[i]!=x);
        }
        // A split is specified by how many copies acquire the new bit.
        vector<Vec> choices;
        for(int a=0,b;a<17;a=b){
            b=a+1;while(b<17&&w[b]==w[a])b++;
            int m=b-a;
            int l=max(0,m-(cap(k.type[w[a]])-4));
            int r=min(m,cap(k.type[w[a]^x])-4);
            if(l>r)return;
            Vec options;
            for(int i=l;i<=r;i++)options.push_back((bit(i)-1)<<a);
            choices.push_back(options);
        }
        vector<Cut> cuts;int containing=0;
        for(auto& [s,b]:k.spaces){
            int room=cap(b)-4;
            U mask=0,bits=0;
            for(int i=0;i<17;i++){
                if(s.test(w[i]))mask|=bit(i);
                if(s.test(x^w[i]))bits|=bit(i);
            }
            if(s.test(x)){
                containing++;
                assert(bits==mask);
                if(popcount(mask)+2>room)return;
            }else{
                assert(!(bits&mask));
                if(popcount(bits|mask)>room)cuts.push_back({mask|bits,bits,room});
            }
        }
        assert(containing==2825);eligible++;
        sort(cuts.begin(),cuts.end(),[](Cut a,Cut b){return pair(2*a.room-popcount(a.mask),a.room)<pair(2*b.room-popcount(b.mask),b.room);});
        auto visit=[&](auto& self,U j,U bits)->void{
            if(j<choices.size()){for(U y:choices[j])self(self,j+1,bits|y);return;}
            splits++;
            for(auto c:cuts)if(popcount(c.mask&~(bits^c.bits))>c.room)return;
            capacity++;
            List19 z=w;for(U m=bits;m;m&=m-1)z[first(m)]^=x;
            if(!local.ok(z))return;
            necessary++;
            out.insert(k.least(z));
        };
        visit(visit,0,0);
    }
};
int main(int argc,char**argv){
    assert(argc==4||argc==5);
    const bool core=argc==5;
    assert(!core||string(argv[4])=="core");
    readrows(argv[1]);general();
    string dir=argv[2];ofstream result(argv[3]);assert(result);
    map<pair<int,U>,pair<int,Act>> maps;
    map<int,set<Trial>> trials;
    const vector<string> inputs=core?vector<string>{"core/g411","core/g413"}:vector<string>{"g414","g416","g427","g428","g432","sg414","sg427","sg428"};
    for(string s:inputs){
        ifstream data(dir+"/"+s+".tsv");assert(data);
        string line;
        while(getline(data,line)){
            istringstream in(line);int h,j;U live;assert(in>>h>>j>>live&&live<256&&live);
            assert(h==stoi(s.substr(s.size()-3)));
            Terms a=readTerms(in,17);List17 w{};
            for(int i=0;i<17;i++)w[i]=a[i][2];
            assert(is_sorted(w.begin(),w.end()));
            for(U l=live;l;l&=l-1){
                U f=first(l);auto key=pair(h,f);
                if(!maps.contains(key))maps[key]=whichK(h,f);
                auto [id,g]=maps.at(key);
                if(cap(id)==4&&(!core||id!=478))trials[id].insert({h,f,w});
            }
        }
        assert(data.eof());
    }
    for(auto& [id,questions]:trials){
        Seven k(dir+"/planes.tsv",id);
        Cases c(k);
        for(auto& t:questions){c.generate(t,maps.at({t.h,t.f}).second);
            if(c.sources%1000==0)cerr<<id<<" processed "<<c.sources<<" of "<<questions.size()<<endl;
        }
        for(auto& list:c.out){
            result<<id;
            for(U x:list)result<<" "<<k.K.lift(x);
            result<<"\n";
        }
        cout<<id<<" sources "<<c.sources<<" admissible "<<c.eligible<<" splits "<<c.splits<<" cap "<<c.capacity
            <<" dyad "<<c.necessary<<" unique "<<c.out.size()<<endl;
    }
    result.close();assert(result);
}
