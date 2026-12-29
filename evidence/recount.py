"""Recount split choices before tests on spaces missing the marked direction.
Use actual nine-bit spaces (no basis transport or representative selection).
Read only the qualified grouped outputs and the checked table.
"""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import sys
assert sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode and __debug__
D=Path(sys.argv[1])
def span(b):
    s={0}
    for x in b:s|={x^v for v in s}
    return frozenset(s)
def maps():
    def swap(x):return (x&7)<<3|(x&56)>>3|x&448
    def cycle(x):return (x&63)<<3|x>>6
    def shear(x):return x^((x&7)<<3)
    def tr(x):return sum(((x>>(3*i+j))&1)<<(3*j+i) for i,j in product(range(3),repeat=2))
    return [[f(x) for x in range(512)] for f in (swap,cycle,shear,tr)]
A=maps()
def fill(T,i):
    active=[T]
    while active:
        t=active.pop()
        if t in orbit:
            assert orbit[t]==i
            continue
        orbit[t]=i
        for action in A:active.append(frozenset(action[x] for x in t))
basis={};caps={};orbit={}
for line in (D/'original.tsv').read_text().splitlines():
    i,c,n,*bs=map(int,line.split())
    if n not in (2,3):continue
    basis[i]=bs[:-1]
    caps[i]={410:6,478:4}.get(i,c)
    fill(span(basis[i]),i)
assert len(orbit)==43435+788035
def project(D,word):
    return D|frozenset(word^x for x in D)
def enumerate_splits(core):
    inputs=['core/g411','core/g413'] if core else ['g414','g416','g427','g428','g432','sg414','sg427','sg428']
    questions=defaultdict(set)
    for name in inputs:
        masks=defaultdict(int)
        with (D/(name+'.tsv')).open() as f:
            for line in f:
                h,j,m,*terms=map(int,line.split())
                masks[tuple(terms[2::3])]|=m
        for w,m in masks.items():
            for l in range(1,8):
                if m>>l&1:
                    base=basis[h]
                    def value(x):
                        return (base[0] if x&1 else 0)^(base[1] if x&2 else 0)^(base[2] if x&4 else 0)
                    k=frozenset(value(x) for x in range(8) if (x&l).bit_count()%2==0)
                    q=orbit[k]; x=next(v for v in base if v not in k)
                    if caps[q]==4 and (not core or q!=478):questions[q].add((h,l,k,x,w))
    results=[]
    for i,Q in sorted(questions.items()):
        nums=Counter()
        for h,l,k,x,w in Q:
            ways=1
            for y,n in Counter(w).items():
                a,b=(caps[orbit[project(k,v)]]-4 for v in (y,x^y))
                ways*=sum(j<=b and n-j<=a for j in range(n+1))
            assert ways>0
            nums[ways]+=1
        results.append((i,len(Q),sum(x*y for x,y in nums.items())))
        print('core' if core else 'five',results[-1],sorted(nums.items()))
    return results
assert enumerate_splits(False)==[(478,44,2151936),(480,327,8985824),(481,29,147776),(482,8,40960),(483,91,1639936)]
assert enumerate_splits(True)==[(479,419,1800832),(480,8795,267920064),(481,1257,17724160)]
