// Seventeen to nineteen. Test all ordered assignments in 64-lane blocks, including
// permuted copies of equal quotient labels. Compare full normalized sets per K and route.
#include "dyad_test.hpp"
#include <ctime>
using namespace checkgeom;
using namespace std;
using Row=Bundle<19>;
static L lane[64][64][7];
static void prep(){
    for(U m=0;m<64;m++)for(U f=0;f<64;f++)for(int r=0;r<7;r++)
        for(U z=0;z<64;z++)if(popcount(m&(f^z))<=r)lane[m][f][r]|=flag(z);
}
struct Raw{
    int id;
    U sel;
    array<P,17> words;
    bool operator<(const Raw& b)const{return tie(id,sel,words)<tie(b.id,b.sel,b.words);}
};
struct Cut{
    U top,mask,flip;int cap;
    L good[7]{};
    Cut(U m,U f,int c):top(m>>6),mask(m),flip(f),cap(c){
        for(int j=0;j<=6;j++)good[j]=lane[m&63][f&63][j];
    }
};
struct Run{
    const Space& s;
    Allowed ok;
    L tried=0,cap=0,used=0,examined=0;
    set<Row> all;
    Run(const Space& k,Tests& t):s(k),ok(s,t){}
    void lift(const Raw& r,const Label& action){
        tried++;
        U h=s.tab.table[r.id][group(r.sel)];
        U x=s.base[act(action,h)];assert(x&&s.type(x)==r.id);
        Row side{};side[17]=side[18]=x;
        for(int j=0;j<17;j++){
            U z=s.base[act(action,r.words[j])];
            side[j]=min(z,z^x);assert(side[j]);
        }
        vector<Cut> todo;
        for(auto&[a,k]:s.cuts){
            U zero=0,one=0;
            for(int j=0;j<17;j++){
                if(has(a,side[j]))zero|=bit(j);
                if(has(a,side[j]^x))one|=bit(j);
            }
            if(has(a,x)){
                assert(zero==one);if(2+popcount(one)>k)return;
            }else{
                assert(!(zero&one));if(popcount(zero|one)>k)todo.emplace_back(zero|one,zero,k);
            }
        }
        ++examined;
        sort(todo.begin(),todo.end(),[](const Cut& a,const Cut& b){
            return 2*a.cap-popcount(a.top)<2*b.cap-popcount(b.top);
        });
        for(U upper=0;upper<bit(11);upper++){
            L possible=~L(0);
            for(auto& cut:todo){
                int rem=cut.cap-popcount(cut.top&(upper^(cut.flip>>6)));
                if(rem<0){possible=0;break;}
                if(rem<6)possible&=cut.good[rem];
                if(!possible)break;
            }
            for(;possible;possible&=possible-1){
                U w=U(countr_zero(possible))|(upper<<6);
                ++cap;Row row=side;
                for(;w;w=remove(w))row[group(w)]^=x;
                sort(row.begin(),row.end());
                all.insert(row);
            }
        }
    }
    void compare(string file){
        set<Row> outcome;
        for(auto& r:all)if(ok.pass(r)){used++;outcome.insert(s.least(r));}
        auto expected=s.read<19>(file,s.id);
        cout<<s.id<<" assignments "<<tried<<" processed starts "<<examined<<" raw cap "<<cap
            <<" literal "<<all.size()<<" dyads "<<used<<" distinct "<<outcome.size()
            <<" reference "<<expected.size()<<endl;
        assert(outcome==expected);
    }
};
static vector<U> kernel(const Atlas& a,int h,U f){
    auto& v=a.table[h];assert(v.size()==3&&f>0&&f<8);
    vector<U> cols;
    for(U z=1;z<=7;z++)if(!dot(z,f)){
        U b=0;for(U k=z;k;k=remove(k))b^=v[group(k)];
        cols.push_back(b);
    }
    assert(cols.size()==3&&!(cols[0]^cols[1]^cols[2]));
    cols.pop_back();return cols;
}
static void route(const Atlas& a,Tests& t,string dir,bool core){
    set<Raw> all;
    vector<string> files=core?vector<string>{"core/g411","core/g413"}:
        vector<string>{"g414","g416","g427","g428","g432","sg414","sg427","sg428"};
    for(auto& name:files){
        ifstream f(dir+"/"+name+".tsv");assert(f);
        for(string line;getline(f,line);){
            istringstream row(line);Raw w;U num,mask;
            assert(row>>w.id>>num>>mask&&w.id==stoi(name.substr(name.size()-3))&&!(mask&1)&&mask<256);
            for(auto& x:w.words){U p,q;assert(row>>p>>q>>x&&p&&q&&x);}
            row>>ws;assert(row.eof());
            for(;mask;mask=remove(mask)){w.sel=group(mask);all.insert(w);}
        }
        assert(f.eof());
    }
    set<pair<int,U>> labels;
    for(auto& item:all)labels.emplace(item.id,item.sel);
    set<pair<int,U>> acted;
    for(int k=478;k<=483;k++){
        Space s(a,k,dir);Run driver(s,t);
        map<pair<int,U>,Label> choose;
        for(auto key:labels){
            auto v=kernel(a,key.first,key.second);
            for(auto it=a.matrices.rbegin();it!=a.matrices.rend();++it)if(s.fixes(*it,v)){
                assert(acted.insert(key).second);choose[key]=*it;break;
            }
        }
        if(k==478&&core)continue;
        for(auto& w:all){
            auto it=choose.find({w.id,w.sel});
            if(it!=choose.end())driver.lift(w,it->second);
        }
        driver.compare(dir+(core?"/core.tsv":"/five.tsv"));
        cerr<<k<<" "<<core<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    for(auto z:labels)if(!acted.contains(z)){
        auto v=kernel(a,z.first,z.second);bool found=false;
        for(auto& g:a.matrices){
            Low sub;for(U x:v)sub.put(act(g,x));
            for(int k=484;k<=491;k++)if(sub.a==Low(a.table[k]).a){
                assert(a.capacity[k]<4);found=true;break;
            }
            if(found)break;
        }
        assert(found);
    }
}
int main(int argc,char**argv){
    assert(argc==2);string d=argv[1];
    prep();Atlas a(d);Tests t;
    route(a,t,d,false);route(a,t,d,true);
}
