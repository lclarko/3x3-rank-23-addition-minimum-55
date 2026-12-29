// Independent completion for the case of three distinct doubled labels spanning H.
#include "complete.hpp"
using namespace m55a;
int main(int argc,char**argv){
    assert(argc==4||argc==5);bool compact=argc==5;readrows(argv[1]);
    auto dir=string(argv[2]);ofstream output(argv[3]);
    const vector<string> sources=compact?vector<string>{argv[4]}:vector<string>{"g414","g416","g427","g428","g432","sg414","sg427","sg428"};
    for(string src:sources){
        int id=stoi(src.substr(src.size()-3));
        auto v=orig[id].v;
        auto H=basis(v);
        auto words=span(v);
        ifstream input(dir+"/"+src+".tsv");assert(input);
        string line;
        L seen=0,eligible=0,frames=0,probes=0,correct=0,multiple=0,bases=0,formulas=0;
        while(getline(input,line)){
            istringstream in(line);
            U i,key,live;assert(in>>i>>key>>live&&int(i)==id&&live&&live<256);
            Terms a=readTerms(in,17);
            assert(check(a,H)&&individual(a,v,254,true)==live);
            for(int j=1;j<17;j++)assert(a[j-1][2]<=a[j][2]);
            seen++;
            if(dim(live)<3)continue;
            eligible++;
            auto inspect=[&](const Terms& t){
                frames++;
                U usable=individual(t,v,live,false);
                if(dim(usable)<3)return;
                probes++;
                Vec masks[8];
                U poss=0,sel[8]{},shift[8]{};
                for(U z=usable;z;z&=z-1){
                    int j=first(z);
                    sel[j]=dual(j,v);
                    shift[j]=insertions(t,sel[j]);
                    for(U m:masks2(t,sel[j]))if(m55a::rank(residual(t,sel[j],m))==2){
                        masks[j].push_back(m);correct++;poss|=bit(j);
                    }
                }
                if(dim(poss)<3)return;
                multiple++;
                for(int x=1;x<8;x++)for(int y=x+1;y<8;y++)for(int z=y+1;z<8;z++){
                    if(!(x^y^z)||!m55a::in(poss,x)||!m55a::in(poss,y)||!m55a::in(poss,z))continue;
                    int q[3]={x,y,z};
                    U lbl[3]{};
                    for(U w:words){
                        U pattern=0;
                        for(int j=0;j<3;j++)pattern|=parity(w,sel[q[j]])<<j;
                        if(has_single_bit(pattern))lbl[first(pattern)]=w;
                    }
                    assert(lbl[0]&&lbl[1]&&lbl[2]);
                    for(auto m:masks[x])for(auto n:masks[y])for(auto l:masks[z]){
                        U mask[3]{m,n,l};Terms exterior=t;bases++;
                        array<Two,3> factor[3];
                        for(int j=0;j<3;j++){
                            int f=q[j];
                            for(U r=mask[j]^shift[f];r;r&=r-1)exterior[first(r)][2]^=lbl[j];
                            factor[j]=ways2(residual(t,sel[f],mask[j]));
                        }
                        if(compact){
                            // The marked words are independent of the final pair bases.
                            for(int j=0;j<3;j++)append2(exterior,lbl[j],factor[j][0]);
                            assert(check(exterior,{}));formulas++;
                            output<<bases-1<<" "<<seen-1;put(output,exterior);continue;
                        }
                        for(auto e:factor[0])for(auto f:factor[1])for(auto g:factor[2]){
                            Terms result=exterior;
                            append2(result,lbl[0],e);append2(result,lbl[1],f);append2(result,lbl[2],g);
                            assert(check(result,{}));formulas++;
                            output<<id<<" "<<seen-1<<" "<<key<<" "<<bases-1;put(output,result);
                        }
                    }
                }
            };
            restore_pairs(a,inspect);
        }
        assert(input.eof()&&output);
        cout<<src<<" seen "<<seen<<" span3 "<<eligible<<" frames "<<frames<<" individual "<<probes
            <<" masks "<<correct<<" span3 "<<multiple<<" bases "<<bases<<" expanded "<<formulas<<endl;
    }
    output.close();assert(output);
}
