"""Read every priced multiset and verify the truth table of all available helper sets."""
from pathlib import Path
from itertools import product,permutations
import math,json,sys
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
sys.path.insert(0,str(Path(__file__).resolve().parent))
from price_read import domains,read
def worlds(w):
    # Map a roster representative to all possible pre-canonicalized orientations.
    for a,b,t in product(permutations(range(3)),permutations(range(3)),range(2)):
        p=[0]
        for i,j in product(range(3),repeat=2):
            m=1<<(3*b[j]+a[i] if t else 3*a[i]+b[j])
            p += [v|m for v in p]
        yield tuple(sorted(p[y]for y in w)),(t,*a,*b)
def run(d,where,produce):
    bank=domains(d)
    ordered=sorted(bank)
    path=where/'literal.tsv'
    if produce:
        with path.open('x') as f:
            for n,w in enumerate(ordered):print(n,*w,file=f)
        return
    assert len(ordered)==15161
    positives=set()
    for (n,z),(j,q),w in zip(read(path),read(where/'helpers.tsv'),ordered,strict=True):
        assert n==j==z[0]==q[0] and z[1:]==w and len(q)==8
        cost=q[1];assert cost==len({v for v in w if v&(v-1)}) and 11<=cost<=13
        ok=False
        for h in range(3):
            cases,accepted=q[2+2*h:4+2*h]
            assert cases==(math.comb(511-9-cost,h)if cost+h<=13 else 0) and 0<=accepted<=cases
            if accepted:assert cost+h==13;ok=True
        if ok:positives.add(w)
    rows=json.loads((d/'end/roster.json').read_text())
    lookup={}
    for r in rows:
        for w,info in worlds(r['words']):
            assert w not in lookup
            lookup[w]=(r['id'],*info)
    assert len(lookup)==2304
    found=set()
    for w in positives:
        for i,src in bank[w]:
            for name,j in src:
                assert not name.startswith('single-') and name!='axis'
                found.add((name,j,i,*lookup[w]))
    with (d/'end/roster-links.tsv').open()as f:
        lines=[s.split() for s in f]
    recorded={(name,*map(int,k))for name,*k in lines}
    assert len(recorded)==len(lines)==532 and found==recorded
    assert {t[3]for t in found}==set(range(32))
    print('Successful literal lists',len(positives),'complete source and grid links',len(found),'classes',len(rows))
if __name__=='__main__':
    assert len(sys.argv)==4 and sys.argv[3] in ('start','finish')
    run(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3]=='start')
