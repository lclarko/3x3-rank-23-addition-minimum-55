"""Independently change coordinates on every marked list in the replay."""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import product,combinations
import sys
from functools import cache
if not __debug__ or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B')
F=[r for r in combinations(range(1,8),3) if r[0]^r[1]^r[2]]
def dual(r):return tuple(next(z for z in range(1,8) if all((z&w).bit_count()%2==(i==j)for j,w in enumerate(r))) for i in range(3))
def cross(a,b):return sum(1<<(3*i+j)for i,j in product(range(3),repeat=2)if (a>>i)&(b>>j)&1)
def grid(r,c):return sum(1<<cross(a,b)for a in r for b in c)
grids=[grid(r,c)for r,c in product(F,F)]
assert len(set(grids))==784
@cache
def transform(i):
    r,c=F[i//28],F[i%28]
    checks=[cross(a,b)for a in dual(r)for b in dual(c)]
    out=[sum(((x&v).bit_count()%2)<<j for j,v in enumerate(checks))for x in range(512)]
    assert len(set(out))==512 and [out[cross(a,b)]for a in r for b in c]==[1<<j for j in range(9)]
    return out
def read(f):
    with f.open()as q:
        for j,t in enumerate(q):
            assert t.endswith('\n')
            yield j,tuple(map(int,t.split()))
def cases(d):
    for p in sorted((d/'blocks').iterdir()):
        for j,r in read(p/'w.tsv'):
            if r[0]==1:yield 'single-'+p.name,j,r[9:]
        for j,r in read(p/'two.tsv'):
            w=tuple(sorted(r[4::3]))
            if len(set(w))==21:yield p.name,j,w
    for j,row in read(d/'axis3.tsv'):yield 'axis',j,row
    for j,r in read(d/'three.tsv'):
        if j%27==0:yield 'H432',j,tuple(sorted(r[6::3]))
    for i in (411,413):
        for j,r in read(d/'core'/f'h{i}.tsv'):yield 'H'+str(i),j,tuple(sorted(r[4::3]))
def domains(d):
    jobs=defaultdict(list)
    for src,j,w in cases(d):
        assert len(w)==23 and 1<=w[0]<=w[-1]<512
        jobs[w].append((src,j))
    print('distinct output lists',len(jobs),'rows',sum(map(len,jobs.values())),flush=True)
    opened=defaultdict(list)
    for w,src in jobs.items():
        hit=sum(1<<z for z in set(w))
        for i,v in enumerate(grids):
            demand=(hit&~v).bit_count()
            if demand>13:continue
            h=transform(i);a=tuple(sorted(h[x]for x in w))
            assert len({x for x in a if x&(x-1)})==demand
            opened[a].append((i,src))
    print('distinct literal questions',len(opened),'raw histogram',Counter(len({x for x in a if x&(x-1)}) for a in opened),flush=True)
    return opened
if __name__=='__main__':domains(Path(sys.argv[1]))
