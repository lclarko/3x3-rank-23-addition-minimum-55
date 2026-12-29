// Derived from the independent square search. Admit all scalar-feasible lists, including pure ones.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cstdint>
#include <string>
// Private audit. Generate the output lists and solve each residual problem before comparing.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#ifdef __APPLE__
#include <pthread/qos.h>
inline int local_priority(){return pthread_set_qos_class_self_np(QOS_CLASS_BACKGROUND, 0);}
#else
inline int local_priority(){return 0;}
#endif
using namespace std;
using I=uint64_t;
using L=array<int,11>;
using Mask=array<I,64>; // row u contains admissible nonzero v
using Formula=array<int,11>;
int par(int i){return popcount(unsigned(i))&1;}
I bit(int v){return I(1)<<v;}
I dy[64][64], oddv[64];
vector<array<int,16>> small;
vector<array<int,4096>> inner;
Mask valid,first;
int lower[16];
I target[16];
int scalar=0,lists=0,kept=0; long nodes=0,answers=0;
set<L> ss;
set<Formula> solutions;
void init(){
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)if(a!=b)
 for(int c=1;c<=3;c++)for(int d=1;d<=3;d++)if(c!=d)for(int r=0;r<2;r++){
   array<int,16> tr{};
   for(int i=1;i<16;i++){
     int j=countr_zero((unsigned)i);
     if(r)j=(j/2)+(j%2)*2;
     int x=j/2?b:a,y=j%2?d:c;
     tr[i]=tr[i&(i-1)]^((x&1?y:0)^(x&2?y*4:0));
   }
   small.push_back(tr);
 }
 for(int u=1;u<64;u++)for(int v=1;v<64;v++){
   if(par(u&v))oddv[u]|=bit(v);
   for(int i=0;i<6;i++)if((u>>i)&1)dy[u][v]|=I(v)<<(6*i);
   valid[u]|=bit(v);
 }
 for(int h=1;h<16;h++){
   lower[h]=3*(1+(((h&1)*((h>>3)&1))^(((h>>1)&1)*((h>>2)&1))));
   for(int j=0;j<4;j++)if(h>>j&1)for(int k=0;k<3;k++)target[h]^=dy[1<<(3*(j/2)+k)][1<<(3*(j%2)+k)];
 }
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++)if(a!=b&&a!=c&&b!=c&&(a^b^c)){
   int g[8]={0,a,b,a^b,c,a^c,b^c,a^b^c},q[8]={};
   for(int v=1;v<8;v++)for(int z=1;z<8;z++)if((par(z&a)+2*par(z&b)+4*par(z&c))==v)q[v]=z;
   array<int,4096> act{};
   for(int u=1;u<64;u++)for(int v=1;v<64;v++)act[u*64+v]=(g[u&7]+8*g[u>>3])*64+q[v&7]+8*q[v>>3];
   inner.push_back(act);
 }
 assert(inner.size()==168&&small.size()==72);
 for(int u=1;u<64;u++)for(int v=1;v<64;v++){
   bool best=true;for(auto &a:inner)if(a[64*u+v]<64*u+v)best=false;
   if(best)first[u]|=bit(v);
 }
}
L canonW(L w){
 L best=w;
 for(auto &act:small){L x=w;for(int &a:x)a=act[a];sort(x.begin(),x.end());best=min(best,x);}
 return best;
}
void words(L &w,int i,int start){
 if(i<11){for(int j=start;j<=15;j++){w[i]=j;words(w,i+1,j);}return;}
 lists++;
 for(int h=1;h<16;h++){int n=0;for(int z:w)n+=par(z&h);if(n<lower[h])return;}
 ++scalar;
 kept++;ss.insert(canonW(w));
}
Formula normalize(Formula f){
 sort(f.begin(),f.end());Formula best=f;
 for(auto &a:inner){
   Formula g=f;for(int&x:g)x=(x&~4095)+a[x&4095];sort(g.begin(),g.end());best=min(best,g);
 }
 return best;
}
struct State{I m[16]{};int n[16]{};};
bool allowed(I m,int n,Mask &a,bool &restricts){
 // All possible values of the residual linear map, with one preimage each.
 int l[64]={},pre[64]={},vec[64]={};I row=1;int sz=1;
 for(int j=0;j<6;j++){
   int b=(m>>(6*j))&63;
   if((row>>b)&1)continue;
   for(int t=0;t<sz;t++){vec[sz+t]=vec[t]^b;row|=bit(vec[t]^b);}
   sz*=2;
 }
 int rank=countr_zero(unsigned(sz));
 if(rank>n || (n&&rank==0))return false;
 restricts=n-rank<2;
 if(!restricts)return true;
 int column[6]={};
 for(int j=0;j<6;j++)for(int i=0;i<6;i++)column[j]|=((m>>(6*i+j))&1)<<i;
 for(int x=1;x<64;x++){
   int j=countr_zero(unsigned(x));
   int u=l[x]=l[x&(x-1)]^column[j];
   pre[u]=x;
 }
 for(int u=1;u<64;u++)a[u]=rank==n?(row&oddv[pre[u]]):(pre[u]?~I(1):row&~I(1));
 return true;
}
int weights[16];
Formula f;
void dfs(State st,int todo,int low[16],int depth){
 ++nodes;
 Mask A[16];bool use[16];
 for(int h=1;h<16;h++)if(!allowed(st.m[h],st.n[h],A[h],use[h]))return;
 if(!todo){solutions.insert(normalize(f));answers++;return;}
 int k=0,best=4097;Mask chosen{};
 for(int x=1;x<16;x++)if(todo>>x&1){
   Mask cur=depth?valid:first;
   for(int h=1;h<16;h++)if(use[h]&&par(h&x))for(int u=1;u<64;u++)cur[u]&=A[h][u];
   int n=0;
   for(int u=1;u<64;u++){
     if(low[x]>=64*u){if(low[x]>=64*u+63)cur[u]=0;else cur[u]&=~((bit(low[x]-64*u+1))-1);}
     n+=popcount(cur[u]);
   }
   if(!n)return;
   if(n<best){best=n;k=x;chosen=cur;}
 }
 assert(k);
 int before=low[k];--weights[k];
 for(int u=1;u<64;u++)for(I bs=chosen[u];bs;bs&=bs-1){
   int v=countr_zero(bs);State t=st;
   for(int h=1;h<16;h++)if(par(k&h)){t.m[h]^=dy[u][v];--t.n[h];}
   f[depth]=(k<<12)+64*u+v;
   // After a first-slot anchor, leave all further members of that label free.
   low[k]=depth?64*u+v:0;
   dfs(t,weights[k]?todo:todo^(1<<k),low,depth+1);
 }
 ++weights[k];low[k]=before;
}
int main(){
 assert(local_priority()==0);
 init(); L w{};words(w,0,1);
 cerr<<"multisets "<<lists<<" pass "<<kept<<" canonical "<<ss.size()<<endl;
 assert(lists==4457400&&scalar==20757&&kept==20757);
 int count=0,negative=0;
 for(auto &x:ss){
   int todo=0,lo[16]={};State st{};
   fill_n(weights,16,0);
   for(int k:x){todo|=1<<k;weights[k]++;}
   for(int h=1;h<16;h++){st.m[h]=target[h];for(int k:x)st.n[h]+=par(h&k);}
   auto first_node=nodes,first_answer=answers;
   auto old=solutions.size();
   dfs(st,todo,lo,0);
   negative+=answers==first_answer;
   cout<<"C "<<count;
   for(int k:x)cout<<" "<<k;
   cout<<" "<<nodes-first_node<<" "<<answers-first_answer<<" "<<solutions.size()-old<<"\n";
   if((++count)%50==0)cerr<<count<<" nodes "<<nodes<<" leaves "<<answers<<" orbits "<<solutions.size()<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 cerr<<"completed "<<count<<" nodes "<<nodes<<" leaves "<<answers<<" orbits "<<solutions.size()<<endl;
 assert(count==349&&negative==337&&nodes==23691&&answers==4806&&solutions.size()==504);
 cerr<<"negative "<<negative<<" positive "<<count-negative<<" scalar "<<scalar<<endl;
 for(const auto& g:solutions){cout<<"F";for(int k:g)cout<<" "<<k;cout<<"\n";}
 cout.flush(); assert(cout);
}
