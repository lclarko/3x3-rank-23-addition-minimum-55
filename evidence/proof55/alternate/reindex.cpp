// Grow all subspace orbits using three generators only. Verify every incidence query by membership.
#include "independent.hpp"
using namespace checkgeom;
using namespace std;
L gaussian(int d,int j){
    L n=1;for(int k=0;k<j;k++)n=(n*((L(1)<<(d-k))-1))/((L(1)<<(k+1))-1);
    return n;
}
int main(int argc,char**argv){
    assert(argc==2);
    string dir=argv[1];Atlas a(dir);
    unordered_map<Label,int,Key> requested;
    int covered=0;
    for(int id:{410,411,413,414,416,427,428,432,478,479,480,481,482,483}){
        Space s(a,id,dir);
        for(auto&[raw,k]:s.supra){
            Low v(a.table[id]);
            for(int i=0;i<s.d;i++)if(has(raw,i))v.put(s.full[i]);
            vector<U> list;for(auto z:v.a)if(z)list.push_back(z);
            assert(list.size()==a.table[k].size());
            Pair check{};
            for(U z:extend(list))add(check,s.base[z]);
            assert(raw==check);
            auto [p,newAnswer]=requested.emplace(v.a,k);
            if(!newAnswer)assert(p->second==k);
            covered++;
        }
        int d=s.d==64?6:7;
        L count=0;for(int j=0;j<=d;j++)count+=gaussian(d,j);
        assert(count==s.supra.size());
        cout<<id<<" "<<d<<" "<<s.supra.size()<<" "<<s.groupMaps.size()<<endl;
    }
    vector<Label> gens(3);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        gens[0][3*i+j]=bit(3*((i+1)%3)+j);
        gens[1][3*i+j]=bit(3*i+j)|(i==0?bit(3+j):0);
        gens[2][3*i+j]=bit(3*j+i);
    }
    U images[3][512];
    for(int j=0;j<3;j++){
        assert(find(a.matrices.begin(),a.matrices.end(),gens[j])!=a.matrices.end());
        for(U z=0;z<512;z++)images[j][z]=act(gens[j],z);
    }
    L histogram[10]{},total=0;set<Label> classes;
    for(int k=0;k<496;k++){
        int d=int(a.table[k].size());
        unordered_set<Label,Key> seen;
        vector<Label> queue={Low(a.table[k]).a};seen.insert(queue[0]);
        for(size_t m=0;m<queue.size();m++){
            auto label=queue[m];
            if(auto t=requested.find(label);t!=requested.end()){
                assert(t->second==k);requested.erase(t);
            }
            for(const auto& perm:images){
                Low image;for(U x:label)if(x)image.put(perm[x]);
                if(seen.insert(image.a).second)queue.push_back(image.a);
            }
        }
        assert(classes.insert(*min_element(queue.begin(),queue.end())).second);
        assert(56448%queue.size()==0);
        histogram[d]+=queue.size();total+=queue.size();
    }
    assert(requested.empty()&&classes.size()==496);
    for(int j=0;j<10;j++)assert(histogram[j]==gaussian(9,j));
    cout<<"Orbit partition "<<classes.size()<<" "<<total<<" queries "<<covered<<endl;
}
