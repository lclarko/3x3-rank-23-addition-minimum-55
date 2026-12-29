"""Read the integer program in Upper.lean as data. Re-evaluate without invoking Lean."""
from ast import literal_eval
from pathlib import Path
from itertools import product
import json,re,sys
if not __debug__ or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B with assertions')
root=Path(__file__).resolve().parents[1]
def read():
    source=(root/'formal/edition/Mission53/Upper.lean').read_text()
    def data(name):
        m=re.findall(r'^def '+name+r' : [^=\n]+:= (\[[^\n]*\]|\[\n.*?^\])\n',source,re.S|re.M)
        assert len(m)==1,name
        return literal_eval(m[0])
    def tape(name,n,m):
        # A list in the public operational definition stores newest gates first.
        g=list(reversed(data(name)))
        wires=[[int(i==j) for j in range(n)] for i in range(n)]
        for a,b,c,d in g:
            assert 0<=a<len(wires) and 0<=b<len(wires) and c in (-1,1) and d in (-1,1)
            wires.append([c*x+d*y for x,y in zip(wires[a],wires[b],strict=True)])
        taps=data(name+'Outputs')
        assert len(taps)==m and 0<=min(taps)<=max(taps)<len(wires)
        return [wires[j] for j in taps],dict(inputs=n,gates=g,taps=taps)
    u,a=tape('PA',9,23)
    v,b=tape('PB',9,23)
    w,c=tape('PC',23,9)
    assert (u,v,w)==tuple(data(s) for s in ('uRows','vRows','directWRows'))
    assert [len(x['gates']) for x in [a,b,c]]==[14,13,28]
    for i,j,k in product(range(9),repeat=3):
        assert sum(u[t][i]*v[t][j]*w[k][t] for t in range(23))==int(i%3==j//3 and k==3*(i//3)+j%3)
    def word(z):return sum((b&1)<<j for j,b in enumerate(z))
    small=tuple((word(x),word(y),word(z)) for x,y,z in zip(u,v,zip(*w),strict=True))
    assert len(small)==23 and all(min(t)>0 for t in small)
    return dict(stages=[a,b,c],U=u,V=v,direct_output_matrix=w,binary_terms=small)
if __name__=='__main__':
    result=read()
    with Path(sys.argv[1]).open('x') as f:print(json.dumps(result,indent=2,sort_keys=True),file=f)
    print('Signed 55 verified, 14 + 13 + 28, all 729 exact integer coefficients and all taps.')
