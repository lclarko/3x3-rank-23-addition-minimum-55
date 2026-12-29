#include "solve.hpp"
int main(int argc,char**argv){
    assert(argc==6);readrows(argv[1]);general();prepare();
    int id=stoi(argv[3]);
    Seven h(argv[2],id);
    ifstream data(argv[4]);ofstream out(argv[5]);assert(data&&out);
    int total=0,solved=0;L n=0,l=0,k=0,m=0;
    Solver<19,2,Seven> g(h,out);set<List19> seen;
    string row;
    while(getline(data,row)){
        int key=total++;
        istringstream in(row);int q,mode,routes;
        assert(in>>q>>mode>>routes&&routes>0&&routes<16&&2<=mode&&mode<=3);
        assert(q==id);
        List19 w;int count[128]{};
        for(auto& a:w){
            U y;assert(in>>y&&y&&y<512);
            a=h.K.encode(y);
            assert(h.K.lift(a)==y&&++count[a]<=2);
        }
        string last;assert(!(in>>last));
        assert(is_sorted(w.begin(),w.end())&&seen.insert(w).second);
        g.solve(w,key);solved++;
        n+=g.nodes;l+=g.leaves;k+=g.kept;m=max(m,g.nodes);
        if(solved%500==0){cout.flush();cerr<<"through "<<solved<<" nodes "<<n<<" retained "<<k<<endl;}
    }
    cout.flush();out.close();assert(data.eof()&&cout&&out&&solved);
    cerr<<"complete "<<h.id<<" questions "<<solved<<" nodes "<<n<<" max "<<m<<" leaves "<<l<<" kept "<<k<<endl;
}
