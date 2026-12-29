// Reconstruct all dyad groups for a 17- or 19-slot quotient. No decision files as input.
// Candidate vectors in each recursive call are chosen on the B side first.
#pragma once
#include "seven.hpp"
using namespace m55a;
struct Pool {
    L w[8]{};
    void add(U x){w[x/64]|=flag(x%64);}
    void meet(const Pool& b){for(int j=0;j<8;j++)w[j]&=b.w[j];}
    U size()const{U r=0;for(auto x:w)r+=popcount(x);return r;}
    bool any()const{L r=0;for(auto x:w)r|=x;return r;}
};
static Pool all,even[512],odd[512],start[512];
static void prepare(){
    for(U x=1;x<512;x++){
        all.add(x);
        for(U t=0;t<512;t++)(parity(t,x)?odd[t]:even[t]).add(x);
    }
    for(auto [u,v]:representatives())start[v].add(u);
}
struct Rule{
    W row[9],src[9];
    Pool u,v;
    int slack;
    bool setup(const Matrix& m,int n){
        slack=n;
        if(n>=11)return true;
        if(n==0){for(auto x:m)if(x)return false;slack=2;return true;}
        U missing[9];int nullity=0;
        fill_n(row,9,0);
        for(int i=0;i<9;i++){
            U x=m[i],tag=bit(i);
            while(x){
                int j=hi(x);if(!row[j])break;
                x^=row[j];tag^=src[j];
            }
            if(x){
                if(--slack<0)return false;
                int j=hi(x);row[j]=x;src[j]=tag;
            }else{
                missing[nullity++]=tag;
                if(n+nullity>=11){slack=2;return true;}
            }
        }
        if(slack>=2)return true;
        u=all;
        for(int i=0;i<nullity;i++)u.meet(even[missing[i]]);
        if(slack==1)return true;
        v=all;
        for(int j=0;j<9;j++)if(!row[j]){
            U mask=bit(j);
            for(int k=j+1;k<9;k++)if(parity(row[k],mask))mask|=bit(k);
            v.meet(even[mask]);
        }
        return true;
    }
    U pre(U y)const{
        U t=0;assert(y);
        while(y){
            int j=hi(y);
            if(!row[j])return 0;
            y^=row[j];t^=src[j];
        }
        return t;
    }
    void apply(U y,Pool& allowed)const{
        U a=pre(y);
        if(!slack){assert(a);allowed.meet(odd[a]);}
        else if(!a)allowed.meet(u);
    }
};
template<int N,int D,class Context> struct Solver{
    static constexpr int Z=1<<(9-D);

    const Context& h;
    ofstream& answer;
    const Basis& quotient() const{if constexpr(D==3)return h.H;else return h.K;}
    U extension[8]{},frozen=0,members[N]{},hit[Z]{};
    Matrix target[Z]{},res[Z]{};
    array<W,N> w{},u{},v{};
    L nodes=0,leaves=0,kept=0,steps=0;
    int key;
    static constexpr U full=(1u<<N)-1;
    explicit Solver(const Context& a,ofstream& o):h(a),answer(o){
        for(U y=1;y<512;y++){
            U f=0;for(int j=0;j<D;j++)f|=parity(y,orig[h.id].v[j])<<j;
            if(f&&!extension[f])extension[f]=y;
        }
        for(int i=1;i<(1<<D);i++)assert(extension[i]);
        for(int i=1;i<Z;i++)target[i]=slice(h.ys[i]);
    }
    void insert(int i,U a,U b){
        for(int j=1;j<Z;j++)if(hit[j]&bit(i))toggle(res[j],a,b);
    }
    U necessary()const{
        // Every group whose restrictions are not identically zero may use its entire opposite span.
        U mask=(1u<<(1<<D))-2;
        for(bool flip:{false,true})for(U a=1;a<8&&mask;a++){
            U allowed=0;
            for(U z=1;z<8&&allowed!=mask;z++){
                U outer=0;for(int i=0;i<3;i++)if(a&bit(i))outer|=z<<(3*i);
                if(flip)outer=tr(outer);
                U active=0;
                for(int i=0;i<N;i++)if(parity(outer,flip?v[i]:u[i]))active|=members[i];
                Basis space;for(;active;active&=active-1)space.add(flip?u[first(active)]:v[first(active)]);
                for(U s=mask&~allowed;s;s&=s-1){
                    U j=first(s),row=vm(a,flip?tr(extension[j]):extension[j]);
                    U col=0;for(int i=0;i<3;i++)if(z&bit(i))col|=row<<(3*i);
                    if(!space.rem(flip?tr(col):col))allowed|=bit(j);
                }
            }
            mask&=allowed;
        }
        return mask;
    }
    void finish(){
        ++leaves;
        for(int i=0;i<N;i++){
            Basis p,q;
            for(U s=members[i];s;s&=s-1){if(!p.add(u[first(s)])||!q.add(v[first(s)])){assert(h.id==478);return;}}
        }
        for(U i=0;i<9;i++)for(U j=0;j<9;j++){
            U y=i%3==j/3?quotient().encode(bit(i/3*3+j%3)):0;
            for(int t=0;t<N;t++)if(u[t]&bit(i)&&v[t]&bit(j))y^=w[t];
            assert(!y);
        }
        U can=necessary();if(!can)return;
        ++kept;answer<<h.id<<" "<<key<<" "<<can;
        for(int j=0;j<N;j++)answer<<" "<<u[j]<<" "<<v[j]<<" "<<quotient().lift(w[j]);
        answer<<"\n";assert(answer);
    }
    bool reduced(int j,U b)const{
        for(U s=members[j]&~frozen;s;s&=s-1){
            U i=first(s);if(!v[i])continue;
            U p=v[i],q=b;if(int(i)>j)swap(p,q);
            if(first(p)>=first(q)||(p&(q&-q)))return false;
        }
        return true;
    }
    struct Choice{U b;Pool as;};
    void dfs(U open){
        assert((open&~full)==0);
        ++nodes;
        if(!open){finish();return;}
        Rule r[Z];
        Pool left[N],right[N];
        int rules[N][Z/2],num[N]{};
        for(U s=open;s;s&=s-1)left[first(s)]=right[first(s)]=all;
        for(int i=1;i<Z;i++){
            U s=hit[i]&open;
            if(!r[i].setup(res[i],popcount(s)))return;
            if(r[i].slack>=2)continue;
            for(;s;s&=s-1){
                int j=first(s);assert(num[j]<Z/2);rules[j][num[j]++]=i;
                if(!r[i].slack){
                    left[j].meet(r[i].u);right[j].meet(r[i].v);
                    if(!right[j].any()||!left[j].any())return;
                }
            }
        }
        pair<U,int> order[N];int len=0;
        for(U s=open;s;s&=s-1){int j=first(s);assert(len<N&&j<N);order[len++]={left[j].size()*right[j].size(),j};}
        sortShort(order,len);
        U best=bit(20);int pos=-1;
        vector<Choice> choices;
        for(int t=0;t<len;t++){
            int j=order[t].second;vector<Choice> here;U n=0;
            for(int l=0;l<8&&n<best;l++)for(L y=right[j].w[l];y&&n<best;y&=y-1){
                U b=64*l+first(y);
                if(open!=full&&!reduced(j,b))continue;
                Pool allowed=left[j];
                if(open==full)allowed.meet(start[b]);
                for(int k=0;k<num[j]&&allowed.any();k++)r[rules[j][k]].apply(b,allowed);
                if(allowed.any()){n+=allowed.size();here.push_back({b,allowed});}
            }
            if(!n)return;
            if(n<best){pos=j;choices.swap(here);best=n;}
        }
        assert(pos>=0);
        if(open==full)frozen=bit(pos);
        for(auto& c:choices)for(int l=0;l<8;l++)for(L y=c.as.w[l];y;y&=y-1){
            U a=64*l+first(y);
            u[pos]=a;v[pos]=c.b;
            insert(pos,a,c.b);
            dfs(open^bit(pos));
            insert(pos,a,c.b);
            u[pos]=v[pos]=0;
        }
        if(open==full)frozen=0;
    }
    void solve(array<W,N> q,int idx){
        key=idx;w=q;frozen=0;u.fill(0);v.fill(0);
        nodes=leaves=kept=0;
        for(int i=0;i<N;i++){
            members[i]=0;
            for(int j=0;j<N;j++)if(w[i]==w[j])members[i]|=bit(j);
        }
        int best=0;
        for(int f=1;f<Z;f++){
            hit[f]=0;res[f]=target[f];
            for(int i=0;i<N;i++)if(parity(f,w[i]))hit[f]|=bit(i);
            if(!best&&popcount(hit[f])==3&&rank3(h.ys[f])==1)best=f;
        }
        if(best){
            frozen=hit[best];U y=h.ys[best],a=0,b=0;
            for(int i=0;i<3;i++)if(y&(7<<(3*i))){a|=bit(i);b=(y>>(3*i))&7;}
            int k=0;
            for(U t=frozen;t;t&=t-1,k++){
                int j=first(t);u[j]=tr(a<<(3*k));v[j]=b<<(3*k);
                insert(j,u[j],v[j]);
            }
            assert(m55a::rank(res[best])==0);
        }
        dfs(full^frozen);
        cout<<h.id<<" "<<key<<" "<<best<<" "<<nodes<<" "<<leaves<<" "<<kept<<"\n";
        assert(cout);
    }
};
