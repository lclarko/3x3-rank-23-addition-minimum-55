"""Direct matching on the generated short roster. The only inputs are the two short legs."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys, json
assert __debug__ and sys.flags.dont_write_bytecode
sys.path.insert(0,str(Path(__file__).resolve().parent))
from singles import T,tabs,perms,I,units,tape,mm,canonical

def span(x):
    s={0}
    for j in range(3):
        row=(x>>(3*j))&7
        s|={y^row for y in s}
    return sum(1<<a for a in s)

rows=[span(i) for i in range(512)]
cols=[rows[T[i]] for i in range(512)]
rank=[s.bit_count().bit_length()-1 for s in rows]
goals=[sum(1<<(9*(3*i+k)+3*k+j) for k in I) for i,j in product(I,repeat=2)]
def outer(x,y):return sum(y<<(9*i) for i in range(9) if x>>i&1)
def profile(words,left):
    caps=dict.fromkeys(words,255)
    covered=set()
    groups=set()
    for m in range(1,512):
        h=[x for x in words if (m&x).bit_count()&1]
        assert len(h)>=3*rank[m]
        if len(h)==3*rank[m]:
            for x in h:caps[x]&=rows[m] if left else cols[m]
            covered.update(h)
            groups.add(tuple(sorted(set(h))))
    # This is checked on the actual generated authority. There is no default for an uncovered slot.
    assert covered==set(words)
    groups=sorted(groups)
    return tuple((x,n,caps[x],tuple(i for i,g in enumerate(groups) if x in g)) for x,n in sorted(Counter(words).items())),len(groups)
def orient(w,tr,p):
    a=tabs[p,I]
    return tuple(sorted(a[T[x] if tr else x] for x in w))
def solve(pairs):
    piv={}
    for j,(x,y) in enumerate(pairs):
        dyad,tag=outer(x,y),1<<j
        while dyad:
            i=dyad.bit_length()-1
            if i not in piv:
                piv[i]=dyad,tag
                break
            a,b=piv[i];dyad^=a;tag^=b
        if not dyad:return False # dependency contradicts verified tight coverage for a true formula
    w=[0]*23
    for j,x in enumerate(goals):
        tag=0
        while x:
            i=x.bit_length()-1
            if i not in piv:return None
            v,t=piv[i];x^=v;tag^=t
        for i in range(23):
            if tag>>i&1:w[i]|=1<<j
    if not all(w):return ()
    result=tuple(sorted((x,y,z) for (x,y),z in zip(pairs,w,strict=True)))
    mm(result)
    return result

def matches(U,V,counts):
    counts['placements']+=1
    ulist,us=U
    vlist,vs=V
    choices=[]
    for x,n,cap,gx in ulist:
        good=[j for j,(y,_,c,_) in enumerate(vlist) if not cols[y]&~cap and not rows[x]&~c]
        if len(good)<n:return
        choices.append(good)
    if any(sum(j in z for z in choices)<item[1] for j,item in enumerate(vlist)):return
    tasks=[]
    for (x,n,cap,gx),good in zip(ulist,choices,strict=True):
        opts=[js for js in combinations(good,n) if not any(set(vlist[j][3]).intersection(vlist[k][3]) for j,k in combinations(js,2))]
        if not opts:return
        tasks.append((len(opts),-n,-len(gx),x,gx,opts))
    counts['domains']+=1
    tasks.sort()
    needs=[n for y,n,c,_ in vlist]
    a=[]
    # Spans of opposite words already selected in each tight contraction.
    bank=[(0,)]*(us+vs)
    def extend(j,w,undo):
        old=bank[j]
        if w in old:return False
        undo.append((j,old))
        bank[j]=old+tuple(w^z for z in old)
        return True
    def step(i):
        counts['nodes']+=1
        if i==len(tasks):
            assert not any(needs) and len(a)==23
            counts['leaves']+=1
            v=solve(a)
            assert v is not False
            if v is None:counts['miss']+=1
            elif not v:counts['zero']+=1
            else:
                counts['identities']+=1
                yield v
            return
        _,_,_,x,gx,opts=tasks[i]
        for js in opts:
            if any(needs[j]==0 for j in js):continue
            undo=[]
            if all(all(extend(q,vlist[j][0],undo) for q in gx) and
                   all(extend(us+q,x,undo) for q in vlist[j][3]) for j in js):
                for j in js:
                    needs[j]-=1;a.append((x,vlist[j][0]))
                yield from step(i+1)
                for j in js:
                    needs[j]+=1;a.pop()
            for q,prev in reversed(undo):bank[q]=prev
    yield from step(0)

def match(path,out):
    rows_in=json.loads(path.read_bytes())
    bank=[];keys=set()
    for i,r in enumerate(rows_in):
        w=tuple(r['words'])
        assert i==r['id'] and canonical(w)[0]==w and w not in keys
        assert tape(w,13) and tape(w,12) is None
        mm(r['terms'])
        assert w==tuple(t[2] for t in r['terms'])
        keys.add(w);bank.append(w)
    left=[(i,t,profile(orient(w,t,I),True)) for i,w in enumerate(bank) for t in (0,1)]
    right=[(i,t,p,profile(orient(w,t,p),False)) for i,w in enumerate(bank) for t,p in product((0,1),perms)]
    assert len(left)==len(set(s[-1] for s in left)) and len(right)==len(set(s[-1] for s in right))
    counts=Counter();raw=[];statuses=[]
    with (out/'matches.tsv').open('x') as f:
        for i,d,u in left:
            for j,e,q,v in right:
                before=counts['leaves'];n=0
                for terms in matches(u,v,counts):
                    w=tuple(sorted(x[2] for x in terms))
                    print(i,d,j,e,*q,*[x for t in terms for x in t],file=f,flush=True)
                    raw.append(terms);n+=1
                statuses.append((i,d,j,e,*q,counts['leaves']-before,n))
            print("progress",i,d,dict(counts),flush=True)
    with (out/'placement-counts.tsv').open('x')as f:
        for r in statuses:print(*r,file=f)
    print("all placements",dict(counts),flush=True)
    assert counts["placements"]==len(bank)**2*24
    # Only after exhaustive matching, count targets on the third leg.
    assert counts==dict(placements=24576,domains=512,nodes=40210,leaves=64,miss=50,identities=14)
    assert len(raw)==14
    for t in raw:
        mm(t)
        assert len({w for x,y,w in t}-units)==16
    print('All fourteen placements require sixteen distinct nonunit forms.')
if __name__=="__main__":
    match(*map(Path,sys.argv[1:]))
