"""Check the seven-plane table and all concentration cases in inner dimensions one and two."""
from itertools import combinations
import sys
assert __debug__ and sys.flags.dont_write_bytecode
def span(v):
    a={0}
    for x in v:a|={y^x for y in a}
    return a
def image(p,x,y,k):
    a,b=(x,y) if p&1 else (0,0)
    c,d=(x,y) if p&2 else (0,0)
    e,f=(x,y) if p&4 else (0,0)
    return c|((d^a)<<k)|((e^b)<<(2*k))|(f<<(3*k))
def check():
    points=[(image(p,1,0,1),image(p,0,1,1),image(p,1,1,1))for p in range(1,8)]
    assert points==[(2,4,6),(1,2,3),(3,6,5),(4,8,12),(6,12,10),(5,10,15),(7,14,9)]
    assert len(span((6,2,3,12)))==16
    assert len({x for p in (2,4,6,7)for x in points[p-1]})==12
    for k in (1,2):
        n=1<<k
        fibres={v:[]for v in range(n**4)}
        for p in range(1,8):
            for x in range(n):
                for y in range(n):
                    u=x|(y<<k)
                    raw=sum(u<<(2*k*j)for j in range(3)if p>>j&1)
                    fibres[image(p,x,y,k)].append(raw)
        keys=range(1,n**4)
        planes={frozenset(span(v))for j in range(k+1)for v in combinations(keys,j)}
        assert len(planes)==(16 if k==1 else 11051)
        good=[]
        for e in planes:
            pairs={x for v in e for x in fibres[v]}
            if len(pairs)<2*k+len(e).bit_length():continue
            if len(span(pairs))==len(e)*(n*n):good.append(e)
        assert good==[frozenset((x<<k)|(x<<(2*k))for x in range(n))]
        print('Table projection in dimension',k,'subspaces tested',len(planes),'successful',len(good))
if __name__=='__main__':check()
