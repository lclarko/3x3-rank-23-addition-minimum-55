// Union across all H sources. Never reject a list for a missing mark.
#include "filters19.hpp"
using namespace m55a;
int main(int argc,char**argv){
    assert(argc==3);string root=argv[2];readrows(argv[1]);general();
    map<int,map<List19,int>> byK;
    for(auto [name,route]:vector<pair<string,int>>{{"five",1},{"core",2},{"pure",4},{"axis19",8}}){
        ifstream data(root+"/"+name+".tsv");assert(data);string line;int n=0;
        while(getline(data,line)){
            istringstream in(line);int k=478;if(route!=8)assert(in>>k);
            assert(k>=478&&k<=483);
            List19 w;
            for(W& x:w)assert(in>>x&&x&&x<512);
            in>>ws;assert(in.eof()&&is_sorted(w.begin(),w.end()));
            auto& hits=byK[k][w];
            assert(!(hits&route));hits|=route;n++;
        }
        assert(data.eof()&&n>0);
        cout<<name<<" records "<<n<<endl;
    }
    ofstream out(root+"/all19.tsv");assert(out);
    for(auto& [id,lists]:byK){
        Seven k(root+"/planes.tsv",id);
        int triangle_count=0;
        for(auto&[w,route]:lists){
            List19 z{};
            for(int i=0;i<19;i++){
                z[i]=k.K.encode(w[i]);assert(z[i]&&k.K.lift(z[i])==w[i]);
                if(i>=2)assert(z[i]!=z[i-2]);
            }
            assert(is_sorted(z.begin(),z.end())&&k.least(z)==z);
            int mode=2;
            if((route&8)||triangle(k,z)){triangle_count++;mode=3;}
            out<<id<<" "<<mode<<" "<<route;
            for(auto x:w)out<<" "<<x;
            out<<"\n";
        }
        cout<<id<<" total "<<lists.size()<<" also test one double "<<triangle_count<<endl;
    }
    out.close();assert(out);
}
