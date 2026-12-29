// Rerooting the chart cover can change literal orientations of the pure-axis output.
// Record a reversible action on each full marked list. Never use a changed price as an ordinary one.
#include "space55.hpp"
using namespace m55a;
using Row=array<W,23>;
int main(int argc,char**argv){
    assert(argc==4);general();
    auto group=stabilizer(basis({64,128,256}));
    assert(group.size()==4032);
    vector<array<W,512>> perm;
    for(auto g:group){
        auto& p=perm.emplace_back();
        bitset<512> seen;
        for(int j=0;j<512;j++){p[j]=g.w(j);seen.set(p[j]);}
        assert(seen.all()&&!g.t);
    }
    ifstream input(argv[1]);ofstream record(argv[2]),reps(argv[3]);assert(input&&record&&reps);
    set<Row> lists,images;string line;unsigned n=0;
    while(getline(input,line)){
        istringstream in(line);Row v;for(auto& x:v)assert(in>>x&&x>0&&x<512);
        in>>ws;assert(in.eof()&&is_sorted(v.begin(),v.end())&&lists.insert(v).second);
        Row best=v;int t=-1;
        for(int j=0;j<int(perm.size());j++){
            Row x;for(int i=0;i<23;i++)x[i]=perm[j][v[i]];
            sort(x.begin(),x.end());
            if(t<0||x<best){t=j;best=x;}
        }
        auto g=group.at(t);Row back;
        for(int j=0;j<23;j++)back[j]=mul(mul(inv[g.l],best[j]),inv[g.r]);
        sort(back.begin(),back.end());assert(back==v);
        images.insert(best);record<<n++<<" "<<g.l<<" "<<g.r;
        for(auto x:best)record<<" "<<x;
        record<<"\n";
    }
    for(auto& z:images){
        bool firstCol=true;
        for(auto x:z){if(!firstCol)reps<<" ";firstCol=false;reps<<x;}
        reps<<"\n";
    }
    reps.close();record.close();assert(n&&input.eof()&&reps&&record);
    cout<<n<<" marked lists, "<<group.size()<<" actions, "<<images.size()<<" orbits\n";
}
