// Project onto the primary H coordinates by separately constructed transformations,
// use the occupancy bounds alone and compare the exact sets. Compare every base-with-mask.
#include "independent.hpp"
using namespace std;
using namespace checkgeom;
using Seed=array<int,45>;
set<Seed> read_seeds(string path,bool orig,int start=0,int end=58){
    set<Seed> seeds;
    ifstream stream(path);assert(stream);
    string line;
    while(getline(stream,line)){
        istringstream in(line);Seed key;
        if(orig){
            int basis,r,s;
            assert(in>>key[0]>>basis>>key[1]>>r>>s&&r>0&&r<512&&s>=0&&s<512&&s!=r);
            key[2]=1+(s>0);
        }else assert(in>>key[0]>>key[1]>>key[2]);
        int prev=-1;
        for(int j=0;j<14;j++){
            auto& x=key[3+3*j];auto& y=key[4+3*j];auto& w=key[5+3*j];
            assert(in>>x>>y>>w&&x&&x<64&&y&&y<512&&w&&w<32);
            assert(prev<64*w+x);prev=64*w+x;
        }
        in>>ws;assert(in.eof()&&start<=key[0]&&key[0]<end&&seeds.insert(key).second);
    }
    assert(stream.eof());return seeds;
}
int main(int argc,char**argv){
    assert(argc==3);
    string d=argv[1],results=argv[2];Atlas a(d);
    set<Seed> expected=read_seeds(d+"/seed16.tsv",true);
    assert(expected.size()==87222);
    map<int,int> ranges={{0,1},{1,4},{4,5},{5,8},{8,9},{9,30},{30,58}};
    int pos=0;
    for(auto [x,y]:ranges){
        assert(pos==x);pos=y;
        auto got=read_seeds(results+"/"+to_string(x)+"-seeds.tsv",false,x,y);
        for(auto& s:got)assert(expected.erase(s));
    }
    assert(pos==58&&expected.empty());
    cout<<"All 87222 seeds matched by chart, basis, all three forms, actual mask and restricted rank."<<endl;
    for(int h:{411,413}){
        Space s(a,h,d);Label T[8]{};
        for(U c=1;c<8;c++)if((c<4)==(h==411)){
            vector<U> f{4};
            for(U i=1;i<8&&f.size()<3;i++)if(!dot(c,i))f.push_back(64*i);
            assert(extend(f).size()==8);T[c]=s.morphism(f);
        }
        auto stream=[&](string path,set<Bundle<17>>& universe,set<Bundle<17>>& allowed){
            ifstream input(path);assert(input);int c;
            while(input>>c){
                assert(1<=c&&c<=7);
                Bundle<17> w;
                for(auto& x:w){
                    U v;assert(input>>v&&v&&v<64);
                    U cell=(v&3)+((v&28)<<1)+(v&32?64*(c&-c):0);
                    x=Q(s.base[act(T[c],cell)]);
                }
                if((c<4)!=(h==411))continue;
                assert(*min_element(w.begin(),w.end()));
                auto normal=s.least(w);assert(normal[0]&&adjacent_find(normal.begin(),normal.end())!=normal.end());
                if(universe.insert(normal).second&&s.passes(normal))allowed.insert(normal);
            }
            assert(input.eof());
        };
        set<Bundle<17>> old,oldcap,newer,now;
        stream(d+"/core/broad.tsv",old,oldcap);
        for(auto [x,y]:ranges)stream(results+"/"+to_string(x)+".tsv",newer,now);
        auto q=s.read<17>(d+"/core/a"+to_string(h)+".tsv");
        cout<<h<<" old "<<old.size()<<" capped "<<oldcap.size()<<" new "<<newer.size()<<" capped "<<now.size()<<" input "<<q.size()<<endl;
        assert(includes(newer.begin(),newer.end(),old.begin(),old.end()));
        assert(q==oldcap);
        vector<Bundle<17>> extra;
        set_difference(now.begin(),now.end(),q.begin(),q.end(),back_inserter(extra));
        cout<<"additional "<<extra.size()<<endl;
        assert(extra.empty()&&q==now);
    }
}
