"""Small finite tests separate from the Lean proof. Use CPython -B -IS."""
from collections import Counter
from itertools import combinations,product
import sys
if not __debug__ or not (sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit('Use -B -IS')

def linear(A):
    X={0}
    for x in A:
        if x not in X:X.update({x^y for y in X})
    return X

def reachable(n,V):
    have={1<<i for i in range(n)}
    while True:
        more={x^y for x in have for y in have} & (V-have)
        if not more:return have==V
        have|=more

def check(V,D):
    A=V & D
    O=V-D
    B={x^y for x in O for y in O}&A
    common=linear(A)&linear(O)
    assert common==linear(B)
    # Stronger version using only nonzero pairs for the isolation lemma.
    both={x^y for x in V if x for y in V if y}
    for x in V-both:
        assert x.bit_count()==1 and all(y==x or not x&y for y in V)
    return len(common)

def rref(n,k):
    for piv in combinations(range(n),k):
        basis=[1<<i for i in piv]
        free=[(j,1<<u)for j,v in enumerate(piv) for u in range(v)if u not in piv]
        for bits in range(1<<len(free)):
            b=basis[:]
            for m,(j,u)in enumerate(free):
                if bits>>m&1:b[j]|=u
            yield b

def wires():
    for n in range(1,5):
        planes=[linear(b)for k in range(n+1)for b in rref(n,k)]
        assert len(set(map(frozenset,planes)))==len(planes)==[0,2,5,16,67][n]
        start={1<<i for i in range(n)}
        room=sorted(set(range(1<<n))-start)
        tried=Counter()
        sets=0
        for t in range(1<<len(room)):
            V=start|{x for i,x in enumerate(room)if t>>i&1}
            if not reachable(n,V):continue
            sets+=1
            for D in planes:tried[check(V,D)]+=1
        print('dimension',n,'accessible sets',sets,'intersections',tried.total(),sorted(tried.items()))
    # The gate 1+2=3 transmits 1 across D=<1>, and produces the inside
    # value across D=<3>. Counting only one direction misses a dimension.
    V={1,2,3}
    assert check(V,{0,1})==check(V,{0,3})==2
    assert 3 not in {0,1} and 1 not in {0,3} and 2 not in {0,3}
    # An initial dependent family is outside the theorem and can fail.
    V={1,2,4,7}
    outside=V-{1}
    assert 1 in linear(outside) and 1 not in {x^y for x in outside for y in outside}
    print('Transmission, incoming sum and dependent-input controls detected.')

def density():
    rows=[(x&7,(x>>3)&7,x>>6)for x in range(512)]
    cols=[tuple(sum(((x>>(3*j+i))&1)<<j for j in range(3)) for i in range(3)) for x in range(512)]
    rank=[len(linear(a)).bit_length()-1 for a in rows]
    for k,need in enumerate([0,511,43435,788035]):
        if not k:continue
        tally=Counter()
        for basis in rref(9,k):
            p=len(linear(r for x in basis for r in cols[x]))
            q=len(linear(r for x in basis for r in rows[x]))
            if max(p,q)>=1<<k:
                tally['flattening']+=1
                continue
            assert p==q==4 and k==3
            C=linear(basis)
            # Each nonzero probe needs at least three times its rank.
            hits=sum(3*rank[x]for x in C)
            if hits>8*4:
                assert hits==33
                tally['incidences']+=1
                continue
            # A whole two-dimensional family of rank-one probes with
            # common first factor permits the three-slot substitution.
            assert hits==27
            found=False
            for a,b in combinations(C-{0},2):
                if rank[a]==rank[b]==1 and linear(cols[a])==linear(cols[b]):
                    assert a^b in C and rank[a^b]==1
                    found=True
                    break
            assert found
            tally['substitution']+=1
        assert tally.total()==need
        if k==3:assert tally['incidences']==49*6 and tally['substitution']==49*9
        print('probe dimension',k,'spaces',tally.total(),dict(tally),flush=True)
if __name__=='__main__':
    wires()
    density()
