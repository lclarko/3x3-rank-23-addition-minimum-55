// Tracked bases and binary arithmetic from the independent lift verifier.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using L=uint64_t;
using I=unsigned;
inline int low(L x){assert(x);return countr_zero(x);}
inline int bit(int x,int i){return (x>>i)&1;}
inline int dot(int x,int y){return popcount(I(x&y))&1;}
inline int F(int c,int z){return (c&1?z:0) | (c&2?z<<3:0) | (c&4?z<<6:0);}
inline int part(int x,int p){return (x>>(3*p))&7;}
inline int red(int v,int c){return v^F(c,part(v,low(c)));}
template<int n,typename T=I> struct Space{
 T piv[n]={}; int r=0;
 T reduce(T x) const{while(x && piv[low(x)]) x^=piv[low(x)];return x;}
 bool add(T x){if(!(x=reduce(x)))return false; piv[low(x)]=x;r++;return true;}
};
template<int n> struct Tracked {
 L piv[n]={}; int tag[n]={},r=0;
 int add(L x,int y){
  while(x){int j=low(x); if(!piv[j]){piv[j]=x;tag[j]=y;++r;return -1;}
   x^=piv[j];y^=tag[j];}
  return y;
 }
};
inline L outer(int a,int b,int width){
 L x=0;for(;a;a&=a-1)x|=L(b)<<(width*low(a));return x;
}
struct UVR {int u,v,w;bool operator==(const UVR&)const=default;};
using Basis=array<UVR,14>;
