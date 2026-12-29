#include "solve.hpp"
int main(int argc,char**argv){
    assert(argc==6);
    readrows(argv[1]);general();prepare();
    Above h(argv[2],stoi(argv[3]));
    ifstream data(argv[4]);ofstream out(argv[5]);assert(data&&out);
    int id,line=0;L n=0,l=0,k=0,m=0;
    Solver<17,3,Above> g(h,out);set<List17> seen;
    string row;
    while(getline(data,row)){
        istringstream in(row);assert(in>>id&&id==h.id);
        List17 w;for(auto& a:w){U y;assert(in>>y&&y&&y<512);a=h.H.encode(y);assert(h.H.lift(a)==y);}
        string last;assert(!(in>>last));
        assert(w==h.canonical(w)&&seen.insert(w).second);
        g.solve(w,line++);
        n+=g.nodes;l+=g.leaves;k+=g.kept;m=max(m,g.nodes);
        if(line%1000==0){cout.flush();cerr<<"through "<<line<<" nodes "<<n<<" retained "<<k<<endl;}
    }
    cout.flush();out.close();assert(data.eof()&&cout&&out&&line);
    cerr<<"complete "<<h.id<<" questions "<<line<<" nodes "<<n<<" max "<<m<<" leaves "<<l<<" kept "<<k<<endl;
}
