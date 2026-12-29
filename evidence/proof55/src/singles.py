"""Compute the complete marked-leg roster from projection endpoints, before loading any old roster."""
from pathlib import Path
import sys
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
from functools import cache
import json
if not __debug__ or not sys.flags.dont_write_bytecode: raise SystemExit("Use -B with assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from grids import grids,bits,frames,index
from plan import blocks
I=(0,1,2)
perms=list(permutations(I))
units=frozenset(1<<i for i in range(9))
def tr(x):
    return sum((x>>(i*3+j)&1)<<(j*3+i) for i,j in product(I,repeat=2))
def pp(x,a,b):
    return sum((x>>(a[i]*3+b[j])&1)<<(3*i+j) for i,j in product(I,repeat=2))
T=list(map(tr,range(512)))
tabs={(a,b):[pp(x,a,b) for x in range(512)] for a,b in product(perms,repeat=2)}
def images(w):
    for flip in (0,1):
        words=[T[x] if flip else x for x in w]
        for (a,b),p in tabs.items():
            yield (tuple(sorted(p[x] for x in words)),flip,a,b)
def orbit(w):return {x[0] for x in images(w)}
def canonical(w):return min(images(w))
def mm(t):
    assert len(t)==23 and all(0<x<512 for term in t for x in term)
    for i,j in product(range(9),repeat=2):
        y=0
        for u,v,w in t:
            if (u>>i)&(v>>j)&1:y^=w
        assert y==(1<<(3*(i//3)+j%3) if i%3==j//3 else 0)
def move(t,grid,flip,a,b):
    left,right=frames[grid//28],frames[grid%28]
    f=index(grids[grid])
    def rows(x,r):
        return sum(
            (sum(((r[i]>>k)&1)*((x>>(3*k+j))&1) for k in I)&1)<<(3*i+j)
            for i,j in product(I,repeat=2))
    def aligned(u,v,w):
        u=rows(u,left)
        v=T[rows(T[v],right)]
        w=f[w]
        if flip:u,v,w=T[v],T[u],T[w]
        return tabs[a,I][u],tabs[I,b][v],tabs[a,b][w]
    full=tuple(sorted((aligned(*s) for s in t),key=lambda x:(x[2],x[0],x[1])))
    mm(full)
    return full

@cache
def tape(w,budget):
    target=frozenset(w)-units
    def find(bank,left,history):
        bank=set(bank)
        while True:
            missing=sorted(target-bank)
            if not missing:return history
            available=sorted(bank)
            for x in missing:
                t=next((a for a in available if (a^x) in bank),None)
                if t is not None:
                    bank.add(x)
                    history=history+((t,x^t,x),)
                    break
            else:break
        if not left:return None
        tried=set(bank)
        for a,b in combinations(sorted(bank),2):
            z=a^b
            if z in tried:continue
            tried.add(z)
            result=find(bank|{z},left-1,history+((a,b,z),))
            if result is not None:return result
        return None
    ans=None if len(target)>budget else find(units,budget-len(target),())
    if ans is not None:
        bank=set(units)
        for a,b,z in ans:
            assert a in bank and b in bank and a^b==z and z not in bank
            bank.add(z)
        assert len(ans)<=budget and set(w)<=bank
    if cross:
        q=factor_budget(w,budget=budget,all_bases=False,max_states=500000)
        assert q["status"] in ("EXCLUDED","WITNESS")
        if q["status"]=="WITNESS":verify_program(w,q)
        assert bool(ans is not None)==(q["status"]=="WITNESS")
    return ans

@cache
def placements(w):
    assert len(w)==23 and 0<min(w)<=max(w)<512
    s=set(w); mask=sum(1<<z for z in s);raw=0;passed=[]
    for j,b in enumerate(bits):
        need=len(s)-(mask&b).bit_count()
        if need>13:continue
        raw+=1
        v=index(grids[j])
        ordinary=tuple(sorted(v[x] for x in w))
        assert len(set(ordinary)-units)==need
        if tape(ordinary,13) is None:continue
        assert tape(ordinary,12) is None
        passed.append((j,canonical(ordinary)))
    return raw,tuple(passed)

def read(path):
    with path.open() as f:
        for idx,line in enumerate(f):
            yield idx,tuple(map(int,line.split()))
def forms(row,header):
    assert len(row)==header+69
    return tuple(zip(row[header::3],row[header+1::3],row[header+2::3],strict=True))
def run(root,out):
    found={}
    links=[]
    def source(name,tensors):
        stats=Counter(); lists=set(); classes=set()
        for idx,full in tensors:
            mm(full)
            w=tuple(sorted(q[2] for q in full));lists.add(w)
            raw,passes=placements(w)
            stats["inputs"]+=1;stats["raw"]+=raw;stats["passed"]+=len(passes)
            for grid,(key,flip,a,b) in passes:
                t=move(full,grid,flip,a,b)
                assert tuple(p[2] for p in t)==key
                classes.add(key)
                found.setdefault(key,(name,idx,grid,t))
                links.append((name,idx,grid,key,flip,a,b))
        print(name,dict(stats),"distinct",len(lists),"classes",len(classes),flush=True)
    # Every full-list stream. Deduplication is local to a solver block.
    distinct=defaultdict(set)
    for k,n,label in blocks():
        folder=root/'blocks'/label
        twos=set();count=Counter()
        for i,r in read(folder/'w.tsv'):
            mode,j=r[:2]; words=r[9:]
            assert j==k and mode in (1,2) and len(words)==23 and len(set(words))==23-mode
            assert max(Counter(words).values())==2 and tuple(sorted(words))==words
            count[mode]+=1;distinct[k,mode].add(words)
            if mode==1:
                assert not placements(words)[1],("short one-double",label,k,i,words)
            if mode==2:
                assert words not in twos
                twos.add(words)
        print(label,"lists",dict(count),flush=True)
        def selected():
            seen=set()
            for i,r in read(folder/'two.tsv'):
                assert r[0]==i
                t=forms(r,2);w=tuple(sorted(z[2] for z in t))
                mm(t)
                if len(set(w))==21:
                    seen.add(w)
                    yield i,t
            assert seen==twos
        source(label,selected())
    print('distinct after union',sorted((k,len(v)) for k,v in distinct.items()),flush=True)
    axis_count=0;axis_words=set()
    for i,row in read(root/"axis3.tsv"):
        assert len(row)==23 and len(set(row))==20
        assert row not in axis_words and tuple(sorted(row))==row
        axis_words.add(row)
        assert not placements(row)[1],("three pure",i)
        axis_count+=1
    assert axis_count==6476
    def expanded():
        completed=0
        for i,r in read(root/"three.tsv"):
            assert r[0]==432 and r[3]==i//27
            t=forms(r,4)
            mm(t)
            w=tuple(q[2] for q in t)
            if not i%27:
                expected=(r[:4],w)
                block=set()
                yield i,t
            assert expected==(r[:4],w) and t not in block
            block.add(t)
            completed+=1
        assert completed==7128 and len(block)==27
    source("H432",expanded())
    for h in (411,413):
        source(f"H{h}",((i,forms(t,2)) for i,t in read(root/"core"/("h%d.tsv"%h))))
    keys=sorted(found);images_all=set();records=[]
    for i,w in enumerate(keys):
        name,j,grid,t=found[w]
        assert w==tuple(q[2] for q in t) and tape(w,12) is None
        prog=tape(w,13)
        assert prog and len(prog)==13
        images=orbit(w);assert not images&images_all
        images_all|=images
        records.append(dict(id=i,excess=23-len(set(w)),orbit=len(images),words=w,
                    source=[name,j,grid],terms=t,program=prog))
    with (out/'roster.json').open('x') as f:
        json.dump(records,f,sort_keys=True,indent=2,ensure_ascii=True)
        print(file=f)
    with (out/'roster-links.tsv').open('x') as f:
        for name,j,grid,w,d,a,b in links:
            print(name,j,grid,keys.index(w),d,*a,*b,file=f)
    print('marked rows',len(set((n,i) for n,i,*rest in links)),flush=True)
    assert len(images_all)==2304 and len(keys)==32 and Counter(23-len(set(w)) for w in keys)=={2:3,3:21,4:8}
    print("classes",len(keys),"images",len(images_all),"spectrum",Counter(23-len(set(w)) for w in keys))
    print("tape calls",tape.cache_info(),"links",len(links),"SMRT",cross)

cross=False
if __name__=="__main__":
    if len(sys.argv)==4:
        sys.path.insert(0,sys.argv[3])
        from smrt.cheap_factors import factor_budget,verify_program
        cross=True
    run(*map(Path,sys.argv[1:3]))
