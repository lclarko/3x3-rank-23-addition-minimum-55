// Fix the set of extra words, then propagate all XOR triangles until no new wire is known.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#ifdef NDEBUG
#error Enable all assertions
#endif
using namespace std;
using U=unsigned;
using L=uint64_t;
struct Instance{
    U known[512]{},base=0,goal=0,A=0,B=0;
    vector<U> zero,choice[512],optional;
    explicit Instance(vector<int> words){
        for(int i=0;i<9;i++)known[1<<i]=1u<<i;
        U n=9;
        for(int w:words)if(!known[w])known[w]=1u<<n++;
        assert(n>=20&&n<=22);
        goal=(1u<<n)-1;base=511;A=1u<<n;B=1u<<(n+1);
        U list[24]{};for(int j=1;j<512;j++){
            if(!known[j])optional.push_back(j);
            else list[countr_zero(known[j])]=j;
        }
        for(U i=0;i<n;i++)for(U j=i+1;j<n;j++){
            U q=list[i]^list[j],m=(1u<<i)|(1u<<j);
            if(!known[q])choice[q].push_back(m);
            else if(known[q]>(1u<<j))zero.push_back(m|known[q]);
        }
    }
    bool solve(U x,U y)const{
        U bank=base,old=0;
        auto close=[&](U m){if(has_single_bit(m&~bank))bank|=m;};
        while(bank!=old){
            old=bank;
            for(U m:zero)close(m);
            if(x)for(U m:choice[x])close(m|A);
            if(y){
                for(U m:choice[y])close(m|B);
                if(U c=known[x^y])close(A|B|c);
            }
        }
        return (bank&goal)==goal;
    }
};
int main(int argc,char**argv){
    assert(argc==2);ifstream in(argv[1]);assert(in);
    L totals[3]{},yes[3]{};
    int index=0;
    for(string line;getline(in,line);){
        istringstream f(line);vector<int> w(23);int row;assert(f>>row&&row==index++);
        for(int& x:w)assert(f>>x&&x>0&&x<512);
        f>>ws;assert(f.eof()&&is_sorted(w.begin(),w.end()));
        Instance t(w);
        int demand=popcount(t.goal)-9;
        L count[3]{},works[3]{};
        auto doTest=[&](U x=0,U y=0){
            int a=int(bool(x))+int(bool(y));count[a]++;
            if(t.solve(x,y))works[a]++;
        };
        doTest();
        if(demand<13)for(U x:t.optional){
            doTest(x);
            if(demand<12)for(U y:t.optional)if(x<y)doTest(x,y);
        }
        cout<<row<<" "<<demand;
        for(int j=0;j<3;j++){cout<<" "<<count[j]<<" "<<works[j];totals[j]+=count[j];yes[j]+=works[j];}
        cout<<"\n";
    }
    cout.flush();assert(cout&&in.eof());
    for(int j=0;j<3;j++)cerr<<j<<" helpers "<<totals[j]<<" trials "<<yes[j]<<" feasible"<<endl;
}
