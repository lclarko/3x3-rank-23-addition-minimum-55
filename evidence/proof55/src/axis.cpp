#include "base14.hpp"
struct Axis{
    L seeds=0,all=0,spans=0,possible=0,ranktwo=0,kept=0,selectors=0,joins=0,exact=0;
    U right[8]{};
    set<Vec> words3;
    set<List19> words2;

    Basis kp=basis({1,2});
    Axis(){
        for(int j=1;j<=7;j++){
            for(U h:gl)if(vm(4,tr(h))==U(j)){right[j]=h;break;}
            assert(right[j]);
        }
    }
    void add(const Terms& t,U f,U m){
        List19 w;
        for(int i=0;i<17;i++){
            U z=mul(mul(84,t[i][2]),right[f]);
            assert(!(z&7));
            w[i]=kp.encode(z+((m&bit(i))?4:0));
        }
        w[17]=w[18]=kp.encode(4);
        sort(w.begin(),w.end());words2.insert(w);
    }
    void triple(const Terms& t,U a,U b,U c,U ma,U mb,U mc){
        joins++;U w[8]{};
        for(U y=0;y<8;y++)w[parity(y,a)+2*parity(y,b)+4*parity(y,c)]=y<<6;
        assert(w[1]&&w[2]&&w[4]);Vec list={w[1],w[1],w[2],w[2],w[4],w[4]};
        for(int i=0;i<17;i++)list.push_back(t[i][2]+w[((ma>>i)&1)+2*((mb>>i)&1)+4*((mc>>i)&1)]);
        sort(list.begin(),list.end());
        if(set<U>(list.begin(),list.end()).size()==20){words3.insert(list);exact++;}
    }
    void complete(Terms t,const Two& e,U valid){
        append2(t,4,e);assert(t.size()==17);
        // V directions on B=alpha*s^T must span 3 over the sigma support.
        U allowed=0;
        for(U a=valid;a;a&=a-1){
            Basis z;U alpha=first(a);
            for(auto [u,v,w]:t)if(u&64)z.add(vm(alpha,v));
            if(z.rank()==3)allowed|=bit(alpha);
        }
        if(!allowed)return;
        kept++;
        for(int i=0;i<7;i++)for(int j=0;j<9;j++){
            U z=(i<6&&i%3==j/3)?bit(3*(i/3)+j%3):0;
            for(auto [u,v,w]:t)if((u&bit(i))&&(v&bit(j)))z^=w;
            assert(!z);
        }
        map<U,array<Vec,8>> valid_bits;
        for(U f=1;f<=7;f++){
            U eq[7][9]{};
            for(int i=0;i<17;i++){
                auto [u,v,w]=t[i];U projected=v;
                for(int j=0;j<3;j++)if(v&bit(3*j+first(f)))projected^=f<<(3*j);
                for(U a=u;a;a&=a-1)for(U b=projected;b;b&=b-1)eq[first(a)][first(b)]|=bit(i);
            }
            Affine kernel;
            for(auto& row:eq)for(U x:row)assert(kernel.eq(x,0));
            kernel.each(17,[&](U m){
                if(!m)return;
                Matrix b{};
                for(U z=m;z;z&=z-1){auto [u,v,w]=t[first(z)];toggle(b,u,v);}
                U q[7]{};
                for(int j=0;j<7;j++){
                    for(int k=0;k<3;k++)if(b[j]&bit(3*k+first(f)))q[j]|=bit(k);
                    assert(outer(q[j],f)==b[j]);
                }
                bool use=false;
                for(U y=allowed;y;y&=y-1){
                    U alpha=first(y);
                    if(!parity(alpha,q[6]))continue;
                    U X=alpha<<6;for(int j=0;j<6;j++)X|=parity(q[j],alpha)<<j;
                    Matrix r=slice(f<<6);
                    for(U z=m;z;z&=z-1){
                        auto [u,v,w]=t[first(z)];toggle(r,(u&63)^((u&64)?X:0),v);
                    }
                    assert(m55a::rank(r)==2);
                    valid_bits[X][f].push_back(m);selectors++;use=true;
                }
                if(use)add(t,f,m);
            });
        }
        for(auto& [x,d]:valid_bits)for(U a=1;a<8;a++)for(U b=a+1;b<8;b++)for(U c=b+1;c<8;c++)
            if(a^b^c)for(U i:d[a])for(U j:d[b])for(U k:d[c])triple(t,a,b,c,i,j,k);
    }
    void seed(const Terms& input,U m,U hi1,U hi2,const vector<Extra>& more){
        seeds++;
        Matrix g=residual(input,4,m);
        assert(m55a::rank(g)==(hi2?2:1));
        Basis can,actual;can.add(tr(hi1));can.add(tr(hi2));
        for(U x:g)actual.add(x);
        assert(actual.key()==can.key());
        for(auto [t,v,w]:more){
            all++;U valid=0;
            for(U alpha=1;alpha<=7;alpha++){
                Basis z;
                for(U y=t;y;y&=y-1)z.add(vm(alpha,input[first(y)][1]));
                if(z.rank()>=2)valid|=bit(alpha);
            }
            if(!valid)continue;
            spans++;
            Terms a=input;
            for(int i=0;i<14;i++){
                if(t&bit(i))a[i][0]|=64;
                if(m&bit(i))a[i][2]|=4;
            }
            for(U p=0;p<2;p++){
                auto h=g;
                for(U y=t&m;y;y&=y-1)h[6]^=a[first(y)][1];
                if(p)h[6]^=v;
                if(m55a::rank(h)!=2)continue;
                ranktwo++;
                a.push_back({64,v,w+4*p});
                for(auto e:ways2(h))complete(a,e,valid);
                a.pop_back();
            }
        }
    }
};
int main(int argc,char**argv){
    assert(argc==5);
    readrows(argv[1]);general();
    Seven k(argv[2],478);
    ifstream in(argv[3]);assert(in);
    string line;int prev=-1;
    Axis a;
    vector<Extra> more;
    Terms prior;
    while(getline(in,line)){
        istringstream f(line);
        U chart,m,r,s;int id;assert(f>>chart>>id>>m>>r>>s&&m<bit(14)&&id>=0);
        auto t=readTerms(f,14);
        for(auto& [u,v,w]:t){assert(u<64&&w<32);v=tr(v);w=(w&3)|((w&28)<<1);}
        if(id!=prev){more=extras(t);prev=id;prior=t;}else assert(prior==t);
        a.seed(t,m,r,s,more);
    }
    assert(in.eof()&&a.seeds==87222);
    cout<<"seeds "<<a.seeds<<" extras "<<a.all<<" span "<<a.spans<<" rank2 "<<a.ranktwo
        <<" support "<<a.kept<<" eligible selectors "<<a.selectors<<" joins "<<a.joins<<" exact "<<a.exact
        <<" sets3 "<<a.words3.size()<<" raw2 "<<a.words2.size()<<endl;
    set<List19> all;
    for(auto w:a.words2)all.insert(k.least(w));
    ofstream d(string(argv[4])+"/axis3.tsv"),p(string(argv[4])+"/axis19.tsv");
    for(auto& w:a.words3){for(U x:w)d<<x<<" ";d<<"\n";}
    for(auto& w:all){for(U x:w)p<<k.K.lift(x)<<" ";p<<"\n";}
    p.close();d.close();assert(p&&d);
    cout<<"canonical19 "<<all.size()<<endl;
}
