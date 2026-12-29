"""Check both integer tapes and their summands. Optional argument: article source directory."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json,re,sys
if not (__debug__ and sys.flags.no_site and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Use -B -IS with assertions enabled.")
base=Path(__file__).resolve().parent
def unique(pairs):
    out=dict(pairs)
    assert len(out)==len(pairs)
    return out
def bad(_):raise ValueError("nonfinite number")
def read(p):
    return json.loads((base/p).read_bytes(),object_pairs_hook=unique,parse_constant=bad)

def evaluate(n,ops,taps):
    wires=[[int(i==j) for j in range(n)] for i in range(n)]
    for i,j,s,t in ops:
        assert all(type(k) is int for k in (i,j,s,t))
        assert 0<=min(i,j)<=max(i,j)<len(wires) and s in (-1,1) and t in (-1,1)
        wires.append([s*x+t*y for x,y in zip(wires[i],wires[j],strict=True)])
    assert all(type(i) is int and 0<=i<len(wires) and type(s) is int and s in (-1,1) for i,s in taps)
    return [[s*x for x in wires[i]] for i,s in taps]

def verify(triple):
    u,v,w=triple
    for mat,n,m in ((u,23,9),(v,23,9),(w,9,23)):
        assert len(mat)==n and all(len(row)==m and all(type(i) is int for i in row) for row in mat)
    tensor=Counter()
    for t in range(23):
        for a,b,c in product(range(9),repeat=3):
            tensor[a,b,c]+=u[t][a]*v[t][b]*w[c][t]
    assert len(tensor)==729
    expected=Counter((3*i+k,3*k+j,3*i+j) for i,k,j in product(range(3),repeat=3))
    assert tensor==expected
    return list(zip(u,v,zip(*w,strict=True),strict=True))

def paper():
    q=read("proof55/certificates/integer.json")
    stages=q['stages']
    assert [len(s['gates']) for s in stages]==[14,13,28]
    assert [s['inputs'] for s in stages]==[9,9,23]
    vals=[evaluate(s['inputs'],s['gates'],[(i,1) for i in s['taps']]) for s in stages]
    assert vals==[q['U'],q['V'],q['direct_output_matrix']]
    out=verify(vals)
    if len(sys.argv)>1:
        a=Path(sys.argv[1])
        ops={k:{} for k in 'abp'}
        pattern=r'([abp])_\{(\d+)\}&=(-?)\1_\{(\d+)\}([-+])\1_\{(\d+)\}'
        txt=(a/'tape-data.tex').read_text()
        for k,d,s,x,t,y in re.findall(pattern,txt):
            assert int(d) not in ops[k]
            ops[k][int(d)]=[int(x),int(y),-1 if s else 1,1 if t=='+' else -1]
        assert txt.count('=')==55
        taps=re.findall(r'([IJK])&=\(([,\d]+)\)',(a/'tap-data.tex').read_text())
        assert [name for name,_ in taps]==['I','J','K']
        for k,(_,tap),stage in zip('abp',taps,stages,strict=True):
            assert {j:g for j,g in enumerate(stage['gates'],stage['inputs'])}==ops[k]
            assert list(map(int,tap.split(',')))==stage['taps']
        print("Appendix G source: all 55 instructions and 55 taps match.")
    print("Integer circuit: 14 + 13 + 28, all 729 coefficients.")
    return out

def cn():
    p=base/"cn122/certificate.json"
    assert sha256(p.read_bytes()).hexdigest()=="91c36b1165a71d4ba78cd8eb9c51ef9666d05e9162fdef5cba28d1d697a17dff"
    q=read(p)
    vals=[]
    for key,f,n,count in [('U_input_9_to_23','alpha_U_23x9',9,13),('V_input_9_to_23','beta_V_23x9',9,14),('W_output_task_23_to_9','gamma_task_9x23',23,28)]:
        stage=q['circuits'][key]
        assert stage['input_count']==n and stage['gate_count']==len(stage['gates'])==count
        ops=[]
        for slot,g in enumerate(stage['gates'],n):
            assert g['slot']==slot
            ops.append([g[x] for x in ['left','right','left_sign','right_sign']])
        mat=evaluate(n,ops,[(t['slot'],t['sign'])for t in stage['outputs']])
        assert mat==q['factor_coefficients'][f]
        vals.append(mat)
    print("CN122 circuit: 13 + 14 + 28.")
    return verify(vals)
def direct(t):
    return tuple(a*b*c for a,b,c in product(*t))
def turn(t):
    def trans(x):return tuple(x[3*j+i] for i,j in product(range(3),repeat=2))
    u,v,w=t
    rev=(1,2,0) # inverse of old-to-new 201
    return (trans([v[3*rev[i]+j] for i,j in product(range(3),repeat=2)]),
            trans([u[3*i+rev[j]] for i,j in product(range(3),repeat=2)]),trans(w))
A=paper()
B=cn()
assert Counter(map(direct,A))==Counter(direct(turn(t)) for t in B)
print("CN122: all 729 coefficients. The 23 signed summands match after 201 and reflection.")
