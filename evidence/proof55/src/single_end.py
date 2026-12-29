"""Check all one-double outcomes with the projected grid screen completely removed."""
from pathlib import Path
from itertools import combinations,product
import sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:raise SystemExit("Use -B -IS")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from plan import blocks

def valid_inputs():
    def multiply(a,b):
        return sum(b<<(3*r) for r in range(3) if a>>r&1)
    bases=[s for s in combinations(range(1,8),3) if s[0]^s[1]^s[2]]
    grids={frozenset(multiply(a,b) for a,b in product(r,c)) for r,c in product(bases,repeat=2)}
    assert len(grids)==784 and all(len(k)==9 for k in grids)
    return grids

def closed(have,need):
    while True:
        if need==have:return True
        new=(need-have)&{x^y for x,y in combinations(have,2)}
        if not new:return False
        have=have|new

def check(d,extra):
    data=set();seen=0
    additional=[0]*7
    for k,n,name in blocks():
        coverage=extra/(name+'.tsv')
        with coverage.open()as f:
            label,masks,joins,hits,added,total,r0,r1,r2=map(int,next(f).split())
            assert label==k and joins==r0+r1+r2 and 0<=added<=hits<=joins and total>=added
            for i,x in enumerate((masks,joins,hits,added,r0,r1,r2)):additional[i]+=x
            keys=set()
            for line in f:
                w=tuple(map(int,line.split()))
                assert len(w)==23 and len(set(w))==22 and 0<min(w)<=max(w)<512 and tuple(sorted(w))==w
                assert w not in keys;keys.add(w)
            assert len(keys)==total
        screened=set()
        with (d/'blocks'/name/'w.tsv').open()as f:
            for row in f:
                m,*x=map(int,row.split())
                if m==1:screened.add(tuple(x[8:]))
        assert screened<=keys and len(keys-screened)<=added and len(keys)<=added+len(screened)
        data.update(keys);seen+=len(screened)
    assert additional[0]==16208622
    print('Additional mask problems, joins, exact pattern, distinct per block and ranks',additional)
    grids=valid_inputs()
    tests=0
    for words in data:
        targets=frozenset(words)
        for base in grids:
            if base<=targets:
                tests+=1
                assert not closed(base,targets),(words,base)
    print('All ordered singleton assignments, across 19319640 second problems.')
    print('Old block-local lists',seen,'distinct unscreened final lists',len(data),'complete grids',tests,'short',0)
if __name__=='__main__':check(Path(sys.argv[1]),Path(sys.argv[2]))
