"""Independent small tests of the hand proof. No square algorithms or historical result streams."""
from collections import Counter
from functools import reduce
from itertools import combinations,product,permutations
from operator import xor
from pathlib import Path
import sys
if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.no_site):
    raise SystemExit("Use -B -IS with assertions enabled")

def span(X):
    s={0}
    for a in X:s|={x^a for x in s}
    return frozenset(s)

def right(t):
    return span((t&7,t>>3))

def dot(x,y):
    return (x&y).bit_count()%2

def rank(a):
    return len(span((a&7,(a>>3)&7,a>>6))).bit_length()-1

def product3(c,b):
    return sum(b<<(3*i) for i in range(3) if c>>i&1)

def sumfree(X):
    return all((a^b) not in X for a,b in combinations(X,2))

dirs=range(1,8)
planes=set(span(z) for z in combinations(dirs,2))
assert len(planes)==7

def orbits():
    # For each ordered length, classify distinct directions by actual 168-element orbits.
    reps={0:[()]}
    axes=[]
    for v in permutations(dirs,3):
        if len(span(v))!=8:continue
        axes.append([reduce(xor,(v[i]for i in range(3) if j>>i&1),0)for j in range(8)])
    assert len(axes)==168 and all(sorted(a)==list(range(8)) for a in axes)
    for d in range(1,5):
        points=set(permutations(dirs,d))
        roots=[]
        while points:
            v=min(points)
            images={tuple(m[x] for x in v) for m in axes}
            assert images<=points
            roots.append(v);points-=images
        reps[d]=roots
    assert list(map(len,reps.values()))==[1,1,1,2,5]
    return reps

def short_cases():
    allowed={(m,q) for m in range(16)for q in range(4) if m+q<=4 and m>=2*(3-q)}
    assert max(m for m,_ in allowed)==2 and {q for m,q in allowed if m==2}=={2}
    assert 14*32<8*(2**6-1) and 14-6>2**((14-6)-(6-1))-1
    # A two-hit word fixes a pair of independent, mutually dual row vectors.
    rows=[(u,w)for u in (1,2,3)for w in (1,2,3)]
    def projector(z):
        u,w=z
        return sum(u<<(2*i)for i in (0,1)if w>>i&1)
    types=set()
    for a,b in product(rows,repeat=2):
        x,y=projector(a),projector(b)
        if x^y!=9:continue
        assert dot(*a)==dot(*b)==1 and dot(a[0],b[1])==dot(b[0],a[1])==0
        def pattern(p):return ((p>>1)&1,(p>>2)&1,(p&1)^(p>>3))
        assert pattern(x)==pattern(y)
        types.add(pattern(x))
    assert types=={(0,0,1),(0,1,1),(1,0,1)}
    # Normalize the two distinct right directions on each side independently.
    u,v=product3(1,1),product3(2,2)
    squares=Counter()
    for a in range(512):
        heights=tuple(sorted(rank(t)for t in (a,a^u,a^v,a^u^v)))
        squares[heights]+=1
        assert 0 in heights or 3 in heights or 2 in heights
    print('Projector patterns',sorted(types),'four-word rank profiles',len(squares))
    return types

def incidences(reps):
    # Include every sum-free set. The only normalization uses the proven
    # independence of the double check columns and independent coordinate changes on W.
    residual=Counter();seen=Counter();examples={}
    allsub={frozenset((0,z))for z in dirs}|planes
    for r in range(3,7):
        c=7-r
        for d in range(c+1):
            pairs=tuple(1<<j for j in range(d))
            slots=[x for x in range(1,1<<c) if x not in pairs]
            for t in range(max(1,d),1+(1<<(c-1))):
                m=t+d
                if not(4<=m<=12 and 16-m<1<<r):continue
                if r==4 and m<6:continue
                for single in combinations(slots,t-d):
                    X=set(pairs+single)
                    if not sumfree(X):continue
                    for vec in reps[d]:
                        seen[r,t,d]+=1
                        options={a:{span((b,))} for a,b in zip(pairs,vec,strict=True)}
                        allowed=allsub-set.union(set(),*(set(s) for s in options.values()))
                        for x in single:options[x]=set(allowed)
                        for i,j in combinations(range(d),2):
                            shift=pairs[i]^pairs[j]
                            plane=span((vec[i],vec[j]))
                            for x in X:
                                if x^shift in X:
                                    options[x]={p for p in options[x]if p<=plane}
                        if any(not q for q in options.values()):continue
                        if any(sum((1+(x in pairs))for x in X if any(not p<=P for p in options[x]))<6-r for P in planes):
                            continue
                        residual[r,t,d]+=1
                        examples.setdefault((r,t,d),(single,vec))
                        if (r,t,d)==(3,5,4):assert single==(15,)
                        if (r,t,d)==(3,8,1):assert len(span(X))==16 and any(all(dot(x,z)for x in X) for z in range(1,16))
                        if (r,t,d)==(4,3,3):assert len(span(vec))==8
    assert set(residual)=={(4,3,3),(3,5,4),(3,8,1)},(residual,examples)
    print('Normalized incidence tests',seen.total(),'remaining',sorted(residual.items()))

def four_singleton(reps,types):
    # Form all 63*63 rank-one six-by-six maps before computing their quotient.
    def blocks(r,w):
        a,b=r&7,r>>3
        c,d=w&7,w>>3
        return (product3(c,b),product3(d,a),product3(c,a)^product3(d,b))
    triples={blocks(r,w) for r,w in product(range(1,64),repeat=2)}
    count=0
    for b,c in product(reps[4],repeat=2):
        matrices=[product3(v,u)for u,v in zip(b,c,strict=True)]
        assert min(rank(reduce(xor,sk))for k in (2,3,4)for sk in combinations(matrices,k))>=2
        for pattern in product(types,repeat=4):
            total=tuple(reduce(xor,(u*p[i]for u,p in zip(matrices,pattern,strict=True)),0)for i in range(3))
            assert total not in triples,(b,c,pattern,total)
            count+=1
    assert count==2025
    print('Four-double test',count,'against',len(triples),'distinct projected singleton maps')

def dual_rows():
    spaces={span(w) for w in combinations(range(1,64),2)}
    assert len(spaces)==651
    sizes=Counter()
    for space in spaces:
        if len(span(row for a in space for row in (a&7,a>>3)))!=4:continue
        allowed=[]
        for b in dirs:
            good=[]
            for u in (1,2,3):
                f={(a&7 if u&1 else 0)^(a>>3 if u&2 else 0) for a in space}
                if len(f)==2 and all(dot(x,b) for x in f if x):good.append(u)
            if len(good)>=2:allowed.append(b)
        sizes[len(allowed)]+=1
        assert len(allowed)<=2
    print('Two-dimensional A restrictions with right support two',sizes.total(),sorted(sizes.items()))

def hamming():
    words={s for s in range(128)if reduce(xor,(i for i in range(1,8)if s>>(i-1)&1),0)==0}
    basis=[sum(1<<(int(c)-1)for c in v)for v in ('123','145','246','167')]
    assert len(words)==16 and span(basis)==words and all(x.bit_count()==3 for x in basis)
    # Try every syndrome assignment on the proposed basis for a fixed affine
    # hyperplane of odd values. Even N-lifts of the basis force even on the full code.
    odd=set(range(8,16))
    count=0
    for images in product(range(16),repeat=4):
        if any(x in odd for x in images):continue
        assert span(images).isdisjoint(odd);count+=1
    assert count==4096
    print('Hamming lifts',count,'surviving syndrome assignments out of 65536, all even')

def inputs(proof):
    import hashlib,re
    # Compare the four explicit inputs with the named source lines, separately
    # from their derivation using the narrowed numerical interface.
    a=proof/'formal/authority'
    src=(a/'FullTable_02_Wang.lean').read_text().splitlines()
    th=(a/'FullTable_03_Theorems.lean').read_text().splitlines()
    tab=(proof/'formal/edition/Mission53/Original.lean').read_text().splitlines()
    if hashlib.sha256((proof/'CHECKS.sha256').read_bytes()).hexdigest()!='c81d395072829542f0b0064e5d458f3b119fb4278a76bf972487867d0f576187':
        raise ValueError('wrong companion')
    pinned={k:v for v,k in (s.split('  ') for s in (proof/'CHECKS.sha256').read_text().splitlines())}
    for f in (a/'FullTable_02_Wang.lean',a/'FullTable_03_Theorems.lean',proof/'formal/edition/Mission53/Original.lean'):
        assert hashlib.sha256(f.read_bytes()).hexdigest()==pinned[f.relative_to(proof).as_posix()]
    for n,b,low,i,j in [(410,[1,2,4],15,431,463),(248,[1,2,4,8],14,268,293),
                        (249,[1,2,4,80],14,269,294),(87,[1,2,4,8,64],11,106,124)]:
        assert list(map(lambda h:int(h,16),re.findall('0x[0-9a-fA-F]+',src[i-1])))==b
        assert src[i-1].endswith('-- '+str(n))
        assert 'TableExactly (conditions_of_element '+str(n)+') '+str(low)+' ' in th[j-1]
        assert f'⟨{n}, {b}, {low},' in tab[n+12]
        print('Bound location',n,'basis',b,'lower',low)

if __name__=='__main__':
    assert len(sys.argv)in (1,2)
    if len(sys.argv)==2:inputs(Path(sys.argv[1]))
    reps=orbits()
    types=short_cases()
    incidences(reps)
    four_singleton(reps,types)
    dual_rows()
    hamming()
    print('PASS arithmetic checks on the hand proof. No square algorithms read.')
