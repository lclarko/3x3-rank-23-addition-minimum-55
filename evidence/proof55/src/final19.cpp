// Restore K directly. Write all compatible *marked W lists* before computing their cost.
// Branch 1 is x,x,y,x+y. Branch 2 is x,x,y,y. A singleton residual is also
// recorded separately since it could supply y with a triple x,x,x.
#include "seven.hpp"
using namespace m55a;
struct Case{int k,mode;Vec w;};
struct Final{
    ofstream& output;
    ofstream* joins=nullptr;
    int k;
    const Vec& v;
    Vec words;
    U ext[4]{},ker[4]{};
    L read=0,frames=0,tested=0,rankhist[3]{},triple=0,second=0;
    L total[3]{},consistent[3]{},small[3]{};
    set<Vec> distinct[3];int key,step;
    explicit Final(int id,ofstream& o):output(o),k(id),v(orig[k].v),words(span(v)){
        assert(v.size()==2);
        for(int i=1;i<=3;i++){
            ext[i]=dual(i,v);
            for(U w:words)if(w&&!parity(w,ext[i]))ker[i]=w;
            assert(ker[i]);
        }
    }
    void answer(const Terms& t,int f,int g,U m,U n,int mode){
        U x=ker[f],y=ker[g];assert(f!=g&&x!=y);
        Vec list{x,x,y,mode==1?x^y:y};
        U a=insertions(t,ext[f])^m,b=insertions(t,ext[g])^n;
        for(int i=0;i<19;i++)list.push_back(t[i][2]^((a&bit(i))?y:0)^((b&bit(i))?x:0));
        if(mode==2&&joins){
            Terms full=t;
            for(int i=0;i<19;i++)full[i][2]=list[i+4];
            append2(full,y,ways2(residual(t,ext[f],m))[0]);
            append2(full,x,ways2(residual(t,ext[g],n))[0]);
            assert(check(full,{}));
            (*joins)<<total[2]<<" "<<step;
            put(*joins,full);assert(*joins);
        }
        sort(list.begin(),list.end());total[mode]++;
        int size=1;for(int i=1;i<23;i++)size+=list[i]!=list[i-1];
        if(size!=23-mode)return;
        consistent[mode]++;
        if(!distinct[mode].insert(list).second)return;
        output<<mode<<" "<<k<<" "<<key<<" "<<step<<" "<<frames<<" "<<f<<" "<<g<<" "<<m<<" "<<n;
        for(U w:list)output<<" "<<w;
        output<<"\n";
    }
    void solve(Terms& a,U live,int modes){
        read++;
        auto examine=[&](const Terms& t){
            frames++;
            U good=individual(t,v,live,false);
            if(!good)return;
            tested++;
            Vec z[4];
            for(int f=1;f<=3;f++)if(good&bit(f)){
                for(U m:masks2(t,ext[f])){
                    auto r=residual(t,ext[f],m);
                    int d=m55a::rank(r);assert(d<=2);rankhist[d]++;
                    if(d==1&&rank3(ker[f])==1)triple++;
                    if(d==2)z[f].push_back(m);
                    if(!(modes&1))continue;
                    if(d<2){small[1]++;continue;}
                    // Select one singleton. Changing the complement permutes the two roles.
                    int g=f==1?2:1;
                    for(auto pair:ways2(r))for(auto e:pair){
                        second++;
                        for(U n:masks2(t,ext[g],e)){
                            auto rem=residual(t,ext[g],n);
                            toggle(rem,e.first,e.second);
                            if(m55a::rank(rem)<2)small[2]++;
                            answer(t,f,g,m,n,1);
                        }
                    }
                }
            }
            if(modes&2)for(int f=1;f<=3;f++)for(int g=f+1;g<=3;g++)
                for(U m:z[f])for(U n:z[g])answer(t,f,g,m,n,2);
        };
        restore_pairs(a,examine);
    }
    void summary(){
        cout<<k<<" rows "<<read<<" expanded "<<frames<<" probing "<<tested<<" ranks "<<rankhist[0]<<" "<<rankhist[1]<<" "<<rankhist[2]
            <<" possibleTriple "<<triple<<" second "<<second<<" deficient "<<small[1]<<" "<<small[2];
        for(int m=1;m<=2;m++)cout<<" mode"<<m<<" "<<total[m]<<" "<<consistent[m]<<" "<<distinct[m].size();
        cout<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==6||argc==7);
    readrows(argv[1]);general();
    string dir=argv[2];int k=stoi(argv[3]);
    ifstream f(dir+"/front.tsv");assert(f);
    string line;vector<Case> cases;
    while(getline(f,line)){
        istringstream in(line);Case c;int routes;
        assert(in>>c.k>>c.mode>>routes&&c.k==k&&c.mode>=2&&c.mode<=3&&routes>0&&routes<16);
        c.w.resize(19);for(auto& x:c.w)assert(in>>x);
        string rest;assert(!(in>>rest));cases.push_back(c);
    }
    assert(f.eof()&&!cases.empty());
    ifstream data(argv[4]);ofstream out(argv[5]);assert(data&&out);
    Final b(k,out);L solutions=0;ofstream joined;
    if(argc==7){joined.open(argv[6]);assert(joined);b.joins=&joined;}
    while(getline(data,line)){
        istringstream in(line);int id,key;U allowed;
        assert(in>>id>>key>>allowed&&id==k&&cases.at(key).k==k);
        Terms t=readTerms(in,19);
        for(int j=0;j<19;j++)assert(t[j][2]==cases[key].w[j]);
        assert(check(t,basis(orig[id].v))&&individual(t,orig[id].v,14,true)==allowed);
        b.key=key;b.step=solutions++;b.solve(t,allowed,cases.at(key).mode);
    }
    out.close();assert(data.eof()&&out);
    if(b.joins){joined.close();assert(joined);}
    b.summary();
    if(b.rankhist[0]||b.rankhist[1]||b.small[1]||b.triple){cerr<<"additional branch required at "<<k<<endl;return 3;}
}
