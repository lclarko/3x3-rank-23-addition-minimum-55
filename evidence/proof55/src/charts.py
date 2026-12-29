"""Square-to-chart expansion with every invertible outer frame."""
import sys
assert __debug__ and sys.flags.isolated
from time import process_time
from itertools import permutations
from collections import defaultdict,Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sqdata import census
folder=Path(sys.argv[1])
def span(bs):
    a=[0]
    for b in bs:a += [u^b for u in a]
    return a
def space(xs):
    piv={}
    for x in xs:
        while x:
            i=x&-x
            if i not in piv:piv[i]=x;break
            x^=piv[i]
    assert len(piv)==14
    out=[]
    for i in sorted(piv,reverse=True):
        x=piv[i]
        for a in out:
            if (a&-a)&x:x^=a
        out.append(x)
    return tuple(out)
def prod(x,y):
    return sum(y<<(6*j) for j in range(5)if x>>j&1)
mat={(x,y):prod(x,y)for x in range(1,32)for y in range(1,64)}
def elementary(piv):
    a=[1<<j for j in range(30)]
    for x in piv:a[(x&-x).bit_length()-1]=x^(x&-x)
    codes=[]
    for r in range(1,32):
        image=[0]*6
        for b in range(5):
            if r>>b&1:
                for j in range(6):image[j]^=a[6*b+j]
        codes.extend(r*64+y for y,v in enumerate(span(image))if y and v==0)
    return tuple(codes)
def elementary_fast(piv):
    a=[1<<j for j in range(30)]
    for x in piv:a[(x&-x).bit_length()-1]=x^(x&-x)
    codes=[]
    tabs=[span(a[6*i:6*i+6]) for i in range(5)]
    for y in range(1,64):
        for x,r in enumerate(span([u[y] for u in tabs])):
            if x and not r:codes.append(64*x+y)
    return tuple(sorted(codes))
units=(1<<27,1<<28,1<<29)
goals=[sum(1<<(6*(2*i+j)+3*i+k)for i in range(2))for j in range(2)for k in range(3)]+list(units)
def convert(a,b):
    # two-bit images of a vector and columns acted on by the dual
    m=[0,a,b,a^b]
    v=[sum((((x&y).bit_count()&1)<<j)for j,y in enumerate((a,b))) for x in range(4)]
    assert all((m[x]&v.index(y)).bit_count()%2==(x&y).bit_count()%2 for x in range(4) for y in range(4))
    def convert_input(w):
        out=0
        for j in range(3):
            k=v.index((w>>j&1)+2*(w>>(j+3)&1))
            out|=((k&1)+4*(k&2))<<j
        return out
    return list(map(convert_input,range(64))),[m[x&3]+4*m[x>>2]for x in range(16)]
def tr(w):return (w&9)+2*(w>>2&1)+4*(w>>1&1)
transforms=[convert(*x)for x in permutations(range(1,4),2)]
assert len(transforms)==6
output,history=census(folder)
def subset(rows):
    z=[(0,0)]
    for j,tag in rows:z += [(x^tag,m|(1<<j))for x,m in z]
    return z
identities=0; spaces=set();starts=0; selected=set();nsmall=0; owners={}
first={};freq=Counter()
for nrow,(h,*data)in enumerate(history):
    u0,v0=zip(*(divmod(k,64)for k in data))
    for flip,(u,v,w)in enumerate([(u0,v0,output[h]),(v0,u0,tuple(map(tr,output[h])))]):
        for aa,a in transforms:
            x=[aa[k]for k in u]
            w0=[tr(a[tr(k)])for k in w]
            for bb,b in transforms:
                starts+=1
                small=((a[1],a[2]) in {(1,2),(2,1),(3,2)} and (b[1],b[2])==(1,2))
                nsmall+=small
                y=[bb[k]for k in v];z=[b[k]for k in w0]
                constraints=[(j,mat[r&7,s]) for j,(r,s)in enumerate(zip(x,y)) if r&7]
                matches=defaultdict(list)
                for q,mask in subset(constraints[::2]):matches[q].append(mask)
                original=[mat[c,d]for c,d in zip(z,x)]
                for q,n in subset(constraints[1::2]):
                    for m in matches.get(q,()):
                        mask=m|n;identities+=1
                        lifted=[o^((x[j]&7)<<24 if mask>>j&1 else 0) for j,o in enumerate(original)]
                        sp=space(lifted+list(units))
                        first.setdefault(sp,(nrow,flip,a[1],a[2],b[1],b[2],mask));freq[sp]+=1
                        if small:selected.add(sp)
                        if sp not in spaces:
                            for val in goals:
                                for k in reversed(sp):
                                    if (k&-k)&val:val^=k
                                assert not val
                            spaces.add(sp)
assert starts==504*72 and identities==103200 and len(spaces)==10008
print('starts',starts,'lifts',identities,'spaces',len(spaces),'cpu',process_time(),flush=True)
# Characterize the space by its full elementary incidence set.
complete=set()
for sp in sorted(spaces):
    pts=elementary_fast(sp)
    assert pts==elementary(sp)
    assert space(mat[divmod(c,64)] for c in pts)==sp
    complete.add(pts);owners[pts]=sp
assert len(complete)==len(spaces)
# Generate the group on elementary dyads from permutations, transvections and one shear.
generators=[]
for a,b,c in ((2,4,1),(3,2,4),(2,1,4)):
    g=span([a,b,c])
    generators.append((tuple(g[x&7]+8*g[x>>3]for x in range(64)),tuple(range(32))))
for a,b,c in ((2,1,4),(3,2,4),(5,2,4)):
    g=span([a,b,c])
    generators.append((tuple(range(64)),tuple((g[z&3]&3)+4*g[z>>2]for z in range(32))))
generators.append((tuple(x^((x&7)<<3)for x in range(64)),tuple(z^((z>>2)&3)for z in range(32))))
def group(maps,sz):
    e=tuple(range(sz));g={e};todo=[e]
    while todo:
        t=todo.pop()
        for m in maps:
            u=tuple(m[k]for k in t)
            if u not in g:g.add(u);todo.append(u)
    return g
A=group([g[0]for g in generators[:3]],64)
B=group([g[1]for g in generators[3:6]],32)
assert (len(A),len(B))==(168,24)
actions=[]
for shear in [False,True]:
    ulist=[tuple(g[j]for j in generators[-1][0]) if shear else g for g in sorted(A)]
    wlist=[tuple(64*g[j]for j in (generators[-1][1] if shear else range(32)))for g in sorted(B)]
    for a in ulist:
        for b in wlist:actions.append((a,b))
assert len(set(actions))==8064
for a,b in actions:
    assert len(set(a))==64 and len(set(b))==32
    assert all(a[j^k]==a[j]^a[k]for j,k in [(1,2),(1,8),(2,16),(4,32)])
    assert all(b[j^k]==b[j]^b[k]for j,k in [(1,2),(4,8),(8,16),(2,16)])
covered={};pop=[];witness={};points={}
remaining=set(complete)
records=[]
while remaining:
    chart=len(records)
    pts=min(remaining)
    points[chart]=tuple(pts)
    xy=[divmod(k,64)for k in pts]
    count=0;stab=0
    for a,b in actions:
        t=tuple(sorted(b[r]+a[u]for r,u in xy))
        if t==tuple(pts):stab+=1
        if t in complete:
            if t not in covered:
                count+=1;witness[t]=(a,b)
            assert covered.setdefault(t,chart)==chart
    assert stab and len(covered)>len(complete)-len(remaining)
    remaining.difference_update(covered)
    records.append((chart,stab,len(pts),*pts))
    pop.append(count)
print('independent representatives',len(pop),'covered',len(covered),'uncovered',len(complete-covered.keys()),'min per chart',min(pop),'CPU',process_time(),flush=True)
assert len(pop)==58 and min(pop)>0 and not complete-covered.keys()
with (folder/'skip14.tsv').open('x') as f:
    for r in records: print(*r,file=f)
print('all lifts included. Deleting a chart loses at least',min(pop),'spaces')
with (folder/'chart-witness.tsv').open('x') as f:
    for t,chart in sorted(covered.items()):
        sp=owners[t];a,b=witness[t]
        ax=[a[1<<j]for j in range(6)];bx=[b[1<<j]//64 for j in range(5)]
        assert tuple(span(ax))==a and tuple(x*64 for x in span(bx))==b
        inv=tuple(sorted(a.index(z%64)+64*b.index(z&~63) for z in t))
        assert inv==points[chart]
        print(chart,*ax,*bx,*first[sp],freq[sp],int(sp in selected),*sp,file=f)
print('all elementary point sets transported in both directions')

