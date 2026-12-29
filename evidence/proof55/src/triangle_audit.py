"""Independent check of the sole pre-pricing grid exclusion, using inverted incidence bit sets."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import sys
assert __debug__ and sys.flags.dont_write_bytecode and sys.flags.isolated
sys.path.insert(0,str(Path(__file__).resolve().parent))
from input import original
def unit(a,b):
    return sum(1<<(3*i+j) for i,j in product(range(3),repeat=2) if (a>>i)&(b>>j)&1)
triples=[r for r in combinations(range(1,8),3) if r[0]^r[1]!=r[2]]
grids=[tuple(unit(a,b) for a,b in product(x,y)) for x,y in product(triples,repeat=2)]
assert len(grids)==784 and len(set(map(frozenset,grids)))==784
def reach(inputs,goals):
    bank=set(inputs)-{0}
    todo=list(bank)
    while todo:
        a=todo.pop()
        for b in tuple(bank):
            z=a^b
            if z in goals and z not in bank:
                bank.add(z);todo.append(z)
    return goals<=bank
def audit(label,rows,table):
    a,b=table[label][1]
    R=[min(x,x^a,x^b,x^a^b) for x in range(512)]
    assert R.count(0)==4 and len(set(R))==128
    n=len(rows);Q=(n+7)//8
    inv=defaultdict(lambda:bytearray(Q))
    goal=[]
    for i,(m,r,w) in enumerate(rows):
        assert all(x and R[x]==x for x in w)
        goal.append(frozenset(w))
        for x,k in Counter(w).items():
            for j in range(1,k+1):
                inv[x,j][i//8]|=1<<(i%8)
    bank={k:int.from_bytes(z,'little')for k,z in inv.items()}
    left=(1<<n)-1
    proofs={}
    for j,g in enumerate(grids):
        images=[R[x] for x in g]
        hits=left
        for x,c in Counter(images).items():
            if not x:assert c<=2
            else:hits&=bank.get((x,c),0)
        # Iterate by byte, to avoid repeatedly copying large integers.
        if not hits:continue
        found=[]
        for b0,u in enumerate(hits.to_bytes(Q,'little')):
            while u:
                bit=u&-u;u-=bit
                i=8*b0+bit.bit_length()-1
                if reach(images,goal[i]):proofs[i]=j;found.append(i)
        left&=~int.from_bytes(pack(Q,found),'little')
    passed=bypass=0
    for i,(mode,r,w)in enumerate(rows):
        one=i in proofs or bool(r&8)
        assert mode==2+int(one),(label,i,mode,one)
        passed+=one;bypass+=(i not in proofs and bool(r&8))
    print(label,n,'closed',len(proofs),'axis exceptions',bypass,'total second tests enabled',passed,flush=True)
    return proofs
def pack(n,d):
    y=bytearray(n)
    for i in d:y[i//8]|=1<<(i%8)
    return y
def run(work):
    table,_=original()
    data=defaultdict(list)
    with (work/'all19.tsv').open()as stream:
        for s in stream:
            k,mode,r,*w=map(int,s.split())
            assert len(w)==19 and mode in (2,3) and 0<r<16
            data[k].append((mode,r,w))
    assert {k:len(q)for k,q in data.items()}=={478:62255,480:173170,481:398,482:2,483:287}
    with (work/'one-double-grids.tsv').open('x')as f:
        for k,rows in sorted(data.items()):
            answer=audit(k,rows,table)
            for i,g in sorted(answer.items()):print(k,i,g,file=f)
if __name__=='__main__':run(Path(sys.argv[1]))
