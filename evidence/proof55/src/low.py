"""Direct 2^17 residual check of the two exceptional probes in the opposite-side verifier."""
from pathlib import Path
from itertools import product
import sys
if not __debug__ or not sys.flags.dont_write_bytecode: raise SystemExit('Use -B, assertions enabled')

def outer(u,v):
    return sum(v<<(9*j) for j in range(9) if u>>j&1)
def words(y):
    return sum(((y>>(3*(i//3)))&7)<<(9*i+3*(i%3)) for i in range(9))
def rank(x):
    a=b=0
    while x:
        h=x&511
        if h and h!=a and h!=b and h!=a^b:
            if not a:a=h
            elif not b:b=h
            else:return 3
        x>>=9
    return int(bool(a))+int(bool(b))
def grade(f):
    return (f&3)|((f&4)<<3)
def check(src):
    seen=set();matched=set();families=set()
    for line in src.read_text().splitlines():
        t,key,record,frame,sel,ext,mask,can,*tail=map(int,line.split())
        assert (t,sel,ext)==(413,4,32) and len(tail)==51 and 0<=mask<2**17
        a=list(zip(tail[::3],tail[1::3],tail[2::3],strict=True))
        assert min(tail)>0 and max(tail)<512 and (record,frame,sel,mask) not in seen
        seen.add((record,frame,sel,mask));families.add((key,record,frame,tuple(tail)))
        dy=[outer(x,y) for x,y,w in a]
        # Build every subset by adjoining the last new slot.
        subset=[0]
        for h in dy:subset+=[v^h for v in subset]
        p=words(ext)^subset[mask]
        assert len(subset)==2**17 and rank(p)==1
        x=sum(1<<i for i in range(9) if (p>>(9*i))&511)
        y=(p>>(9*((x&-x).bit_length()-1)))&511
        assert outer(x,y)==p
        full=[(u,v,(w&~32)|(((mask>>j)&1)<<5)) for j,(u,v,w) in enumerate(a)]+[(x,y,32)]
        for i,j in product(range(9),repeat=2):
            s=1<<(3*(i//3)+j%3) if i%3==j//3 else 0
            for u,v,w in full:
                if u>>i&1 and v>>j&1:s^=w
            assert s<4
        groups=set();low=[];counts=[]
        for f in range(1,8):
            base=words(grade(f))
            r=[rank(base^m) for m in subset]
            low.extend((f,j) for j,z in enumerate(r) if z<2)
            if 2 in r:groups.add(f)
            counts.append(r.count(2))
        assert sum(1<<f for f in groups)==can and (sel,mask) in low
        matched.update((record,frame,f,m) for f,m in low)
        choices={0}
        for g in groups|{sel}:choices|={g^b for b in choices}
        print('413 question',key,'solution',record,'restored frame',frame,'singleton',sel,mask,
              'dyad',x,y,'rank-two counts',counts,'joint selector-space size',len(choices),flush=True)
        assert len(choices)<8
    assert len(seen)==2 and matched==seen and len(families)==1
    print('PASS two length-18 quotients modulo the pure plane, neither supplies a full three-selector join.')
if __name__=='__main__':check(Path(sys.argv[1]))
