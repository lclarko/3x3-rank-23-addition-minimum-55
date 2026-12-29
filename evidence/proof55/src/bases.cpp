#include "seed.hpp"
ofstream seeds;
int n,chart,p[64],take[14];I x[64],target[9];
Space<30> pre[65];
L nodes,bases,weak,rightOK,leftOK,trym,lines,found;
void check(Tracked<30>&B){
 bases++; Basis a={};
 for(int j=0;j<9;j++){
  int t=B.add(target[j],0);assert(t>=0);
  for(;t;t&=t-1)a[low(t)].v|=1<<j;
 }
 for(int j=0;j<14;j++){
  a[j].u=p[take[j]]&63;a[j].w=p[take[j]]>>6;assert(a[j].v);
 }
 // restriction of the left kernel to row 0, tested only on column 2
 bool ok=false;
 for(int z=1;z<8&&!ok;z++){Space<3> S;for(auto [u,v,w]:a)if(dot(z,u))S.add(v>>6);ok=!S.reduce(z);}
 if(!ok)return;
 weak++;
 ok=false;
 for(int z=1;z<8&&!ok;z++){Space<6>S;for(auto [u,v,w]:a)if(dot(v,z<<6))S.add(u);ok=!S.reduce(z);}
 if(!ok)return;
 rightOK++;
 ok=false;
 for(int z=1;z<8&&!ok;z++){Space<9>S;for(auto [u,v,w]:a)if(dot(z,u))S.add(v);ok=!S.reduce(z<<6);}
 if(!ok)return;
 leftOK++;
 L dy[14];for(int i=0;i<14;i++)dy[i]=outer(a[i].u,a[i].v,9);
 L mat=outer(1,64,9)|outer(2,128,9)|outer(4,256,9);
 for(int i=0;i<16384;i++){
  if(i)mat^=dy[low(i)];
  trym++;int l=0,h=0;bool pass=true;
  for(L y=mat;y;y>>=9){int v=y&511;if(!v||v==l||v==h||v==(l^h))continue;
   if(!l)l=v;else if(!h)h=v;else {pass=false;break;}
  }
  if(!pass)continue;
  assert(l);lines+=!h;found++;
  seeds<<chart<<" "<<weak-1<<" "<<(i^(i>>1))<<" "<<l<<" "<<h;
  for(auto [u,v,w]:a)seeds<<" "<<u<<" "<<v<<" "<<w;
  seeds<<"\n";
 }
}
void visit(int pos,Tracked<30> &B){
 nodes++;
 if(B.r==14){check(B);return;}
 if(B.r+n-pos<14)return;
 // remaining vectors must span after quotient by the forced choices
 auto D=pre[pos]; if(D.r+B.r<14)return;
 if(D.r<14){for(int j=0;j<B.r;j++)D.add(x[take[j]]);if(D.r<14)return;}
 auto C=B;
 if(C.add(x[pos],1<<C.r)<0){take[B.r]=pos;visit(pos+1,C);}
 visit(pos+1,B);
}
int main(int argc,char**argv){
 assert(argc==3);seeds.open(argv[2]);assert(seeds);
 for(int j=0;j<9;j++){
  if(j<6)target[j]|=1<<(6*(j/3)+j%3);
  target[j]|=1<<(6*(2+j/3)+3+j%3);
 }
 ifstream f(argv[1]);assert(f);string line;set<int> charts;int weightSum=0;
 while(getline(f,line)){
  istringstream t(line);int weight;assert(t>>chart>>weight>>n);assert(charts.insert(chart).second&&weight>0&&14<=n&&n<64);weightSum+=weight;
  for(int i=0;i<n;i++){assert(t>>p[i]);assert(p[i]>64&&p[i]<2048&&(p[i]&63));x[i]=outer(p[i]>>6,p[i]&63,6);}
  t>>ws;assert(t.eof()&&is_sorted(p,p+n)&&adjacent_find(p,p+n)==p+n);
  pre[n]={};for(int i=n-1;i>=0;i--){pre[i]=pre[i+1];pre[i].add(x[i]);}assert(pre[0].r==14);
  for(int r=1;r<=31;r++)for(int u=1;u<=63;u++)assert(bool(!pre[0].reduce(outer(r,u,6)))==binary_search(p,p+n,64*r+u));
  Tracked<30>B;visit(0,B);
  cout<<chart<<" cumulative "<<nodes<<" "<<bases<<" "<<weak<<" "<<rightOK<<" "<<leftOK<<" "<<found<<" "<<lines<<endl;
 }
 assert(f.eof()&&charts.size()==58&&bases==1865292&&trym==33847ULL*16384&&found==87222&&lines==15);
 cout<<"charts "<<charts.size()<<" weights "<<weightSum<<" bases "<<bases<<" weak "<<weak<<" right "<<rightOK<<" left "<<leftOK<<" masks "<<trym<<" seeds "<<found<<" rank1 "<<lines<<endl;
 seeds.close();assert(seeds);
}
