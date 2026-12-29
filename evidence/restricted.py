"""Check the numerical reduction in the article with integer bit operations.
Run with CPython -B -IS restricted.py from the companion root. No Lean evaluation.
The 167 underlying lower inequalities are assumed, not tested by this program.
"""
from ast import literal_eval
from functools import cache
from itertools import product
from pathlib import Path
import sys
if not (__debug__ and sys.flags.no_site and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Use -B -IS with assertions enabled.")
P=Path(sys.argv[1]) if len(sys.argv)==2 else Path("proof55")
D=P/"formal/edition/Mission53"
def span(values):
    bank={0}
    for x in values:bank.update([a^x for a in bank])
    return bank
def rank(rows):
    pivots={}
    for x in rows:
        while x:
            if (p:=x.bit_length()) not in pivots:
                pivots[p]=x
                break
            x^=pivots[p]
    return len(pivots)
def rows(x):return [x&7,x>>3&7,x>>6&7]
def tr(x):
    return sum((x>>(3*i+j)&1)<<(3*j+i) for i,j in product(range(3),repeat=2))
def dot(x,y):return (x&y).bit_count()&1
@cache
def mul(x,y):
    return sum(dot(a,b)<<(3*i+j) for i,a in enumerate(rows(x)) for j,b in enumerate(rows(tr(y))))
def linear(F,x):
    result=0
    while x:
        j=x.bit_length()-1
        result^=F[j];x^=1<<j
    return result
def read(n):return (D/(n+".lean")).read_text()
def unpack(s):
    return literal_eval(s.replace('⟨','(').replace('⟩',')').replace('true','True').replace('false','False'))
def seq(name,field):
    s=read(name).split("def "+field+" :",1)[1].split(" := ",1)[1]
    return unpack(s.split("\n\n",1)[0].split("\ntheorem ",1)[0])
gl=[x for x in range(512) if rank(rows(x))==3]
assert len(gl)==168
raw=read("Original").split("def rows : List BoundRow := [",1)[1].split('⟩]',1)[0]
data=unpack("["+raw+"⟩]")
assert len(data)==496
bases={i:b for i,b,r,c in data}
lower={i:r for i,b,r,c in data}
cited=set()
for line in (P/"formal/bounds/cited167.tsv").read_text().splitlines()[1:]:
    i,d,r,b,*_=line.split('\t');i=int(i)
    assert i not in cited and len(bases[i])==int(d) and bases[i]==list(map(int,b.split(','))) and lower[i]==int(r)
    cited.add(i)
assert len(cited)==167
def moved(m,i):
    j,a,b,t=m
    assert j<i and 0<=a<168 and 0<=b<168 and t in (True,False)
    return span(mul(mul(gl[a],tr(x) if t else x),tr(gl[b])) for x in bases[j])
rules={}
for f in sorted((D/'Cores').glob('Step*.lean')):
    for i,moves in seq("Cores/"+f.stem,f.stem):
        assert i not in rules
        rules[i]=moves
assert len(rules)==327 and set(rules)|cited|{321,495}==set(range(496))
for i,moves in sorted(rules.items()):
    ts=[moved(m,i) for m in moves]
    ls=[lower[m[0]] for m in moves]
    S=span(bases[i]);r=lower[i]
    if r==0:continue
    assert all(T>=S for T in ts)
    if max(ls)>=r:continue
    assert len(ts)>1 and len(set.union(*ts))==512 and sum(ls)>(len(ts)-1)*(r-1)
print("327 reductions from earlier rows checked, with 167 cited rows and 321, 495 separate.")
H=span(bases[321]);assert bases[321]==[1,10,160,306] and lower[321]==18
Q=sorted(span([2,4,16,32,64])-{0});assert len(Q)==31
cuts=seq("QBind","witnesses")
assert len(cuts)==89
for m,sub,n in cuts:
    T=moved(m,321)
    assert n==17-lower[m[0]] and {x^y for x in H for y in [0]+sub}==T
assert any(n==0 for _,a,n in cuts)
caps={a[0]:n for _,a,n in cuts if len(a)==1}
assert set(caps)==set(Q)
# Traverse all multisets subject to the 89 literal cuts.
letters=sorted([x for x in Q if caps[x]],key=lambda x:(caps[x],x))
remaining=[sum(caps[y] for y in letters[i:]) for i in range(len(letters)+1)]
limits=[n for _,a,n in cuts]
uses={x:[j for j,(_,a,n) in enumerate(cuts) if x in a] for x in Q}
def visit(j,chosen):
    missing=17-len(chosen)
    if missing<0 or remaining[j]<missing:return
    if not missing:
        yield tuple(sorted(chosen));return
    x=letters[j]
    for count in range(max(0,missing-remaining[j+1]),min(missing,min(limits[h] for h in uses[x]))+1):
        for h in uses[x]:limits[h]-=count
        yield from visit(j+1,chosen+[x]*count)
        for h in uses[x]:limits[h]+=count
candidates=set(visit(0,[]))
assert len(candidates)==99
ops=seq("QOperators","operators")
assert len(ops)==99 and candidates=={tuple(xs) for xs,z in ops}
blocks=sorted({tuple((z>>(9*(23+i)))&511 for i in range(9)) for xs,z in ops if z})
assert len(blocks)==30
def blockrows(F):
    return [sum(rows(F[3*i+j])[r]<<(3*j) for j in range(3)) for i,r in product(range(3),repeat=2)]
for F in blocks:
    assert rank(blockrows(F))==9 and all(linear(F,x)==0 for x in H)
for xs,z in ops:
    if z:
        F=tuple((z>>(9*(23+i)))&511 for i in range(9))
        assert sum(rank(rows(linear(F,x))) for x in xs)<27
# Try every block, including on lists originally assigned to a different test.
excluded=set()
for F in blocks:
    costs={x:rank(rows(linear(F,x))) for x in Q}
    excluded.update(xs for xs in candidates if sum(costs[x] for x in xs)<27)
assert len(excluded)==83 and excluded=={tuple(xs) for xs,z in ops if z}

# For each probe and opposite factor, encode a set of possible output words.
@cache
def options(q,tight):
    allowed=(1<<512)-2
    image={mul(q,y) for y in range(512)}
    dual={mul(tr(q),y):y for y in range(512)}
    over=sum(1<<z for z in image if z)
    if tight:
        return {v:sum(1<<z for z in image if dot(z,d)) for v,d in dual.items()}
    return {v:allowed if v in dual else over for v in range(1,512)}

# A direct test of each surviving slot on all its hitting probes.
def reject(xs):
    allowed=(1<<512)-2
    V={}
    for q in range(1,512):
        if any(dot(q,b) for b in bases[321]):continue
        hits=[x for x in xs if dot(q,x)]
        target=[mul(q,1<<i) for i in range(9)]
        r=rank(target)
        if len(hits)<r:return True
        if len(hits)>r+1:continue
        mask=options(q,len(hits)==r)
        for x in set(hits):
            for v in range(1,512):
                V[x,v]=V.get((x,v),allowed)&mask.get(v,0)
            if not any(V.get((x,v),allowed) for v in range(1,512)):return True
    return False
rem=[xs for xs,z in ops if not z]
assert len(rem)==16 and all(reject(xs) for xs in rem)
assert lower[493]==lower[494]==21 and lower[495]==22
assert rank(blockrows([tr(1<<i) for i in range(9)]))==9
print("321: 89 cuts, 99 lists, 83 block exclusions and 16 scalar exclusions. Swap array at 495 has rank 9.")
