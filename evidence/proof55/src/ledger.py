"""Separate traversal and projection checks for every question and every retained solution."""
from collections import Counter
from pathlib import Path
import sys
if not __debug__ or not sys.flags.dont_write_bytecode or not sys.flags.isolated:raise SystemExit('Use -B -IS')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from plan import core,ordinary,special,totals,blocks
from input import original
table,external=original()

def read(path):
    with path.open() as f:
        for line in f:
            assert line.endswith('\n')
            yield tuple(map(int,line.split()))
def reduce_map(i):
    # Eliminate in the reverse order from the native solver.
    pivots={}
    def red(x):
        for k,z in sorted(pivots.items()):
            if x&k:x^=z
        return x
    for x in table[i][1]:
        y=red(x);assert y
        pivots[y&-y]=y
    return [red(j) for j in range(512)]
def spread(step,x):
    return sum(1<<(step*i) for i in range(9) if x>>i&1)
U=[spread(81,x) for x in range(512)]
V=[spread(9,x) for x in range(512)]
def traversal(q,a,g,i,length,name):
    # q gives (source key,actual projected list) in the exact input order.
    tab=reduce_map(i)
    tensor=0
    for x in range(9):
        for y in range(9):
            if x%3==y//3:tensor ^= tab[1<<(3*(x//3)+y%3)]<<(81*x+9*y)
    totals=Counter()
    results=read(g)
    unique=set()
    for (index,words),record in zip(q,read(a),strict=True):
        assert len(words)==length and words not in unique and 1<=min(words)<=max(words)<=511
        assert words==tuple(sorted(words))
        unique.add(words)
        k,idx,anchor,n,l,s=record
        assert (k,idx)==(i,index) and 0<=anchor<(64 if length==17 else 128)
        assert n and n>=l>=s>=0
        totals.update(questions=1,nodes=n,leaves=l,kept=s)
        here=set()
        for j in range(s):
            row=next(results)
            assert len(row)==3*length+3 and row[:2]==(k,idx)
            assert 0<row[2]<(256 if length==17 else 16) and row[2]%2==0
            assert row[5::3]==words and 0<min(row[3:]) and max(row[3:])<512
            assert row not in here
            here.add(row)
            z=tensor
            for u,v,w in zip(row[3::3],row[4::3],words,strict=True):
                z ^= (U[u]*V[v])*tab[w]
            assert z==0,(name,idx,j)
    assert next(results,None) is None and len(unique)>0
    r=tuple(totals[t] for t in ('questions','nodes','leaves','kept'))
    print(name,i,length,*r,flush=True)
    return r
def run(d):
    # No type left to an implicit file glob.
    keys={}
    for i in (*ordinary,*core):
        root=d if i in ordinary else d/'core'
        for suffix in (('', 's') if i in special else ('',)):
            fname=f'{suffix}a{i}'
            def questions():
                for j,row in enumerate(read(root/(fname+'.tsv'))):
                    assert row[0]==i
                    yield j,row[1:]
            keys[fname]=traversal(questions(),root/f'{suffix}solve{i}.tsv',root/f'{suffix}g{i}.tsv',i,17,fname)
    assert sum(x[0] for x in keys.values())==44440
    sources={}
    for route,(file,n) in enumerate([('five',55003),('core',146792),('pure',38483),('axis19',409)]):
        seen=set()
        for r in read(d/(file+'.tsv')):
            key=r if route<3 else (478,*r)
            assert len(key)==20 and key not in seen and key[0] in totals
            seen.add(key)
            sources[key]=sources.get(key,0)|(1<<route)
        assert len(seen)==n
    assert Counter(key[0] for key in sources)==totals
    sequence=read(d/'all19.tsv')
    previous=()
    for k,n,name in blocks():
        folder=d/'blocks'/name
        def batch():
            nonlocal previous
            for j,z in enumerate(read(folder/'front.tsv')):
                assert z==next(sequence)
                assert len(z)==22 and z[0]==k and z[1] in (2,3)
                key=(k,*z[3:]);assert previous<key and sources.pop(key)==z[2]
                if z[2]&8:assert z[1]==3
                previous=key
                yield j,z[3:]
        keys[name]=traversal(batch(),folder/'report.tsv',folder/'n.tsv',k,19,name)
        assert keys[name][0]==n
    assert not sources and next(sequence,None) is None
    assert sum(x[0] for x in keys.values())==44440+236112 and len(keys)==32
    print('total',*(sum(r[i] for r in keys.values()) for i in range(4)),flush=True)
    with (d/'traversal.tsv').open('x') as f:
        for k,r in sorted(keys.items()):print(k,*r,file=f)
if __name__=='__main__':run(Path(sys.argv[1]))
