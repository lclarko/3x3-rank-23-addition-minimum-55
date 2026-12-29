"""Matching by two rounds of local consistency. Reads only the two short lists until the final comparison."""
import sys,json
from collections import Counter
from pathlib import Path
from itertools import product,permutations
from functools import cache
if not __debug__ or not sys.flags.dont_write_bytecode:raise SystemExit("Use -B with assertions")
I=tuple(range(3));perms=list(permutations(I))
Z=range(512)
def apply(a,b,tr):
    p=[0]
    for i,j in product(I,repeat=2):
        u=1<<(3*a[j if tr else i]+b[i if tr else j])
        p += [v|u for v in p]
    return p
transpose=apply(I,I,True)
def left(x,y):
    a,b,c=y&7,(y>>3)&7,y>>6
    h=(0,a,b,a^b,c,a^c,b^c,a^b^c)
    return h[x&7]|h[(x>>3)&7]<<3|h[x>>6]<<6
def images(y,r):
    if not r:return [left(y,x) for x in Z]
    return [left(x,y) for x in Z]
@cache
def action(y,r):
    p=images(transpose[y],r)
    q={z:i for i,z in enumerate(p)}
    mask=sum(1<<z for z in set(images(y,r)))
    assert mask.bit_count()==len(q)==1<<rank[y]
    return q,mask
def dimension(y):
    group={0}
    for _ in range(3):
        group|={z^(y&7) for z in group};y>>=3
    return 3*(len(group).bit_length()-1)
rank=list(map(dimension,Z))
odd=[sum(1<<w for w in Z if (w&y).bit_count()%2) for y in Z]
def pop(mask):
    while mask:
        v=mask&-mask;mask-=v;yield v.bit_length()-1
def derive(side,act,r):
    data=Counter(act[x] for x in side)
    assert len(side)==23 and min(side)>0 and max(side)<512 and max(data.values())==2
    hits={x:[] for x in data}
    for y in range(1,512):
        h=[x for x in data if (x&y).bit_count()&1]
        z=sum(data[x] for x in h)
        assert z>=rank[y]
        if z==rank[y]:
            p,m=action(y,r)
            for x in h:hits[x].append((y,p,m))
    pairs={}
    for x,h in hits.items():
        assert h
        ext={}
        for z in min(h,key=lambda q:len(q[1]))[1]:
            if not z:continue
            bits=-1
            for y,p,m in h:
                if z not in p:bits=0;break
                bits &= m&odd[p[z]]
                if not bits:break
            if bits:ext[z]=bits
        pairs[x]=ext
    return data,pairs,hits
def joined(a,b,cuts):
    L,T,H=a;R,S,J=b
    edges={}
    for x,k in L.items():
        n=0
        for y in R:
            w=T[x].get(y,0)&S[y].get(x,0)
            if w:edges[x,y]=w;n+=1
        if n<k:return []
    if any(sum((x,y) in edges for x in L)<k for y,k in R.items()):return []
    cuts['initial']+=1
    cuts['edges']+=len(edges)
    cuts['options']+=sum(m.bit_count() for m in edges.values())
    # For each tentative edge, collect the bitset of W values compatible with each other edge.
    # Both directions are necessary. A chosen edge and itself count once.
    X=list(L);Y=list(R);n=len(X)
    assert max(L.values())==max(R.values())==2
    required=[k for k,v in enumerate([*L.values(),*R.values()]) if v==2]
    domain=[]
    for x,y in edges:
        domain.append((x,y,X.index(x),n+Y.index(y)))
    joins=[[]for x in domain]
    def cross(x,y,p,q):
        m=edges[x,y]
        for g,t,h in H[x]:
            if (g&p).bit_count()&1:m &= ~odd[t[q]]
        for g,t,h in J[y]:
            if (g&q).bit_count()&1:m &= ~odd[t[p]]
        return m
    for i,(x,y,a,b) in enumerate(domain):
        for j in range(i+1,len(domain)):
            p,q,c,d=domain[j]
            if (x==p and L[x]==1) or (y==q and R[y]==1):continue
            t=cross(x,y,p,q)
            if not t:continue
            r=cross(p,q,x,y)
            if r:
                joins[i].append((j,c,d,t,r))
                joins[j].append((i,a,b,r,t))
    masks=list(edges.values())
    for step in (1,2):
        new=[]
        for i,(x,y,a,b) in enumerate(domain):
            m=masks[i]
            any1=[0]*(n+len(Y));two=any1.copy()
            any1[a]=any1[b]=m
            for j,c,d,t,r in joins[i]:
                if not masks[j]&r:continue
                two[c]|=any1[c]&t;any1[c]|=t
                two[d]|=any1[d]&t;any1[d]|=t
            for t in any1:m&=t
            for k in required:m&=two[k]
            new.append(m)
        masks=new
        cuts[step,'edges']+=sum(bool(m) for m in masks)
        cuts[step,'terms']+=sum(m.bit_count() for m in masks)
        cuts[step,'possible']+=sum(bool(m) for m in masks)>=23
    return sorted((x,y,w)for (x,y,a,b),m in zip(domain,masks)for w in pop(m))
def force(roster):
    assert len(roster)==32
    banks=[]
    for r in range(2):
        side=[]
        for q in (perms if r else [I]):
            for tr in [0,1]:
                a=apply(q,I,tr)
                for i,w in enumerate(roster):side.append(((i,tr,*q),derive(w,a,r)))
        banks.append(side)
    c=Counter()
    answers=set()
    for (i,l),(j,r) in product(*banks):
        c['visits']+=1
        v=joined(l,r,c)
        if not v:continue
        assert len(v)==len(set((x,y) for x,y,w in v))==23
        assert Counter(x for x,y,w in v)==l[0] and Counter(y for x,y,w in v)==r[0]
        assert len({w for x,y,w in v if w&(w-1)})==16
        for a,b in product(range(9),repeat=2):
            z=0
            for x,y,w in v:
                if (x>>a)&(y>>b)&1:z^=w
            assert z==(1<<(3*(a//3)+b%3) if a%3==b//3 else 0)
        # This file uses the inverse relative permutation to the output of match.py.
        q=j[2:]
        key=(*i[:2],*j[:2],*(q.index(x) for x in I))
        answers.add((*key,*(y for p in v for y in p)))
    assert (c['visits'],c['initial'],c['edges'],c['options'])==(24576,250,22705,256409)
    for t in (1,2):
        print('Round',t,'edges',c[t,'edges'],'possible triples',c[t,'terms'],
              'placements with at least 23 pairs',c[t,'possible'])
    assert len(answers)==14
    return answers

def verify(path):
    roster=[x['words'] for x in json.loads((path/'roster.json').read_bytes())]
    rows=force(roster)
    # Only now read the known successful placements and the third-leg representatives.
    submitted=[tuple(map(int,line.split()))for line in (path/'matches.tsv').read_text().splitlines()]
    assert len(submitted)==len(rows) and set(submitted)==rows
    long_file=Path(__file__).resolve().parents[1]/'certificates/long-rows.json'
    end=json.loads(long_file.read_bytes())
    assert len(end)==8
    for row in end:
        assert len(row)==23 and all(type(x) is int and 0<x<512 for x in row)
        assert len({x for x in row if x&(x-1)})==16
    long={tuple(sorted(m[x] for x in a))for i,j,t in product(perms,perms,(0,1))
           for m in [apply(i,j,t)]for a in end}
    for r in rows:assert tuple(sorted(r[9::3])) in long
    print('All 24,576 pair placements decided in two rounds. Fourteen forced responses with third demand sixteen.')

if __name__=='__main__':verify(Path(sys.argv[1]))
