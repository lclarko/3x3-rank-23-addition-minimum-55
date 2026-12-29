"""Query every nonzero 4 x 6 elementary point of a minimum square's paired span."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sqdata import census
folder=Path(sys.argv[1])
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def dyad(x,y):return sum(x<<(4*j)for j in bits(y))
def rref(seq):
    b={}
    for j,x in enumerate(seq):
        t=1<<j
        while x:
            k=x&-x
            if k not in b:b[k]=x,t;break
            y,z=b[k];x^=y;t^=z
    return b
def rank(seq):return len(rref(seq))
def factor(w):
    a,b=w&3,w>>2
    if a and b and a!=b:return None
    return ((1 if a else 0)+(2 if b else 0),a or b)
def check_formula(W,X,Y):
    assert min(W+X+Y)>0 and max(W)<16 and max(X+Y)<64
    for a in range(6):
        for b in range(6):
            r=0
            for w,x,y in zip(W,X,Y,strict=True):
                if (x>>a)&(y>>b)&1:r^=w
            assert r==(1<<(2*(a//3)+b//3)if a%3==b%3 else 0)
def run():
    maps,cases=census(folder)
    points=[(dyad(w,u),w,u)for w in range(1,16)for u in range(1,64)]
    signatures=Counter();found=[];alltests=0
    for ordinal,(idx,*r)in enumerate(cases):
        u,v=zip(*(divmod(z,64)for z in r))
        w=maps[idx];check_formula(w,u,v);assert len(w)==11
        for side,V in enumerate((u,v)):
            b=rref(dyad(x,y)for x,y in zip(w,V))
            assert len(b)==11
            # Build the linear map to the 13-bit quotient together with preimage tags.
            tab=[]
            for j in range(24):
                t=1<<j;m=0;c=0
                while t:
                    k=t&-t
                    if k not in b:c^=k;t^=k
                    else:
                        y,q=b[k];m^=q;t^=y
                tab.append((c<<11)|m)
            def small(j):
                answers=[0]
                for t in tab[j:j+8]:answers.extend([t^z for z in answers])
                return answers
            a,d,e=map(small,[0,8,16])
            alltests+=len(points)
            for z,x,y in points:
                t=a[z&255]^d[z>>8&255]^e[z>>16]
                if t>=2048 or t.bit_count()<=1:continue
                R=[w[j]for j in bits(t)]+[x];B=[V[j]for j in bits(t)]+[y]
                fold=0
                for g,h in zip(R,B):fold^=dyad(g,h)
                assert fold==0
                rR,rB=rank(R),rank(B)
                signatures[len(R),rR,rB,len(set(R))]+=1
                if len(R)-rB<3:continue
                assert len(R)==len(set(R))==8 and rR==rB==4
                pure=[f for z0 in R if (f:=factor(z0))]
                assert len(pure)==6
                assert sorted((len({a for a,b in pure}),len({b for a,b in pure})))==[2,3]
                m1,m2=[z0 for z0 in R if not factor(z0)]
                assert factor(m1^m2)
                found.append((ordinal,idx,side,t,x,y,*R,*B))
    print('direct elementary queries',alltests,'signature counts',sorted(signatures.items()))
    assert len(found)==27 and alltests==952560
    (folder/'paired.tsv').write_text(''.join(' '.join(map(str,row))+'\n'for row in found))
    print('eligible',len(found),'all size 8 with both ranks 4, six pure labels in a 2 by 3 ruling, two invertibles with rank-one sum')
    # Check the intersection fact used for all pivot changes.
    lines=[]
    for side in range(2):
        for a,b in combinations((1,2,3),2):
            lines.append({x for x in range(1,16)if factor(x)and factor(x)[side]in (a,b)})
    assert all(len(s)==6 for s in lines)and max(len(s&t)for s,t in combinations(lines,2))==4
    print('distinct unions of ruling lines overlap at at most four points')
run()
