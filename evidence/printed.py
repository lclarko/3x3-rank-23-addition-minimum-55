"""Read the article's explicit TeX data independently of the table generator.
Run from the companion root with -B -IS printed.py ../reading.
"""
import ast,json,re,sys
from itertools import product
from collections import Counter
from pathlib import Path
if not (__debug__ and sys.flags.no_site and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Use -B -IS with assertions enabled.")
if len(sys.argv)!=2:raise SystemExit("Give the article source directory.")
A=Path(sys.argv[1])
P=Path(__file__).resolve().parent/'proof55'
D=P/'formal/edition/Mission53'
def lines(name):
    return (A/(name+'-data.tex')).read_text().splitlines()
def numbers(s):return list(map(int,re.findall('[0-9]+',s)))
def refs(name):
    return (P/'certificates'/name).read_text()
def fields(name):
    for s in lines(name):
        if s and s[0].isdigit():
            assert s.endswith('\\\\')
            yield s[:-2].split('&')
def lists(name):
    rows=[]
    for n,s in fields(name):
        assert int(n)==len(rows) and len(numbers(s))==23
        rows.append(numbers(s))
    return rows
S=lists('short')
L=lists('long')
assert len(S)==32 and len(L)==8
assert S==[r['words'] for r in json.loads(refs('roster.json'))]
assert L==json.loads(refs('long-rows.json'))
assert len(set(tuple(x) for x in L))==7
assert all(len(set(x))<=21 and max(Counter(x).values())==2 for x in S)
def placed(xs,a=0,p='012',q='012'):
    assert sorted(p)==sorted(q)==list('012') and a in (0,1)
    ans=[]
    for x in xs:
        z=0
        for i,j in product(range(3),repeat=2):
            u,v=(j,i) if a else (i,j)
            if x>>(3*i+j)&1:z|=1<<(3*int(p[u])+int(q[v]))
        ans.append(z)
    return sorted(ans)
def read_columns(name):
    r=list(fields(name))
    assert all(len(row)==9 for row in r)
    return [tuple(map(int,row[i:i+3])) for i in (0,3,6) for row in r if row[i]]
assert sorted(x&~11 for x in S[0] if x&~11)==[4,4,16,36,48,52,64,128,256,292,292,308,356,436,448,500,500]
assert {x for x in (w^((w&7)<<3) for w in S[0]) if x.bit_count()==1}=={8,16,64,128,256}
placements=list(fields('placement'))
matches=[list(map(int,s.split())) for s in refs('matches.tsv').splitlines()]
assert len(placements)==len(matches)==14 and len({tuple(r[:7]) for r in matches})==14
for k,(record,hit) in enumerate(zip(placements,matches,strict=True)):
    i,t,j,b,p,h,r,s,a=record
    u,v,w=hit[7::3],hit[8::3],hit[9::3]
    assert [int(i),int(t),int(j),int(b)]==hit[:4] and [p.index(str(e)) for e in range(3)]==hit[4:7]
    assert sorted(u)==placed(S[int(i)],int(t)) and sorted(v)==placed(S[int(j)],int(b),p)
    assert placed(w,int(a),r,s)==L[int(h)]
    assert len({x for x in w if x.bit_count()>1})==16
    T=list(zip(u,v,w,strict=True))
    assert len(T)==len(set(zip(u,v)))==23
    if k==0:assert T==read_columns('example')
    for l,m in product(range(9),repeat=2):
        value=0
        for x,y,z in T:
            if (x>>l)&(y>>m)&1:value^=z
        assert value==(1<<(3*(l//3)+m%3) if l%3==m//3 else 0)
low=read_columns('low')
assert len(low)==17
for s in refs('low-413.tsv').splitlines():
    q=numbers(s)
    assert list(zip(q[8::3],q[9::3],q[10::3],strict=True))==low
print("32 short and eight long rows, 14 placements, 10206 coefficients and both printed examples checked.")
source=(D/'Original.lean').read_text().split('def rows : List BoundRow := [')[1].split('⟩]')[0]
data=ast.literal_eval('['+source.replace('⟨','(').replace('⟩',')')+')]')
cited={int(s.split()[0]) for s in (P/'formal/bounds/cited167.tsv').read_text().splitlines()[1:]}
seen=set()
for v in fields('bounds'):
    assert len(v)==8
    for n,b,r,c in (v[:4],v[4:]):
        i=int(numbers(n)[0])
        assert i not in seen and n==str(i)+('$^{*}$' if i in cited else '')
        seen.add(i)
        idx,basis,lower,cap=data[i]
        assert i==idx and basis==numbers(b) and lower==int(r)
        assert int(c)=={90:10,94:10,410:6,478:4}.get(i,cap)
assert seen==set(range(496)) and len(cited)==167
def entries(name):
    return sorted(tuple(numbers(x)) for r in fields(name) for x in r if x)
transport=[tuple([int(i),int(l),int(r),int(t=='true')]) for i,l,r,t in re.findall(r'\(⟨(\d+),(\d+),(\d+),(true|false)⟩,',(D/'QBind.lean').read_text())]
assert len(transport)==89 and entries('cuts')==sorted(transport)
tags=[int(z) for z in re.findall(r'^  \(\[.*\], (\d+)\)',(D/'QOperators.lean').read_text(),re.M)]
assert len(tags)==99
blocks={tuple((z>>(9*(23+j)))&511 for j in (1,2,4,5,6)) for z in tags if z}
assert len(blocks)==30 and entries('operators')==sorted(blocks)
print("496 numerical bases, lower values and final caps, 167 source marks, 89 transports and 30 block maps checked.")
