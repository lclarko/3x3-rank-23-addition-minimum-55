"""Read the witness certificates and check the two-round implication without native binaries."""
from pathlib import Path
from itertools import product,permutations
import json,sys
if not __debug__ or not sys.flags.dont_write_bytecode:raise SystemExit("Use -B with assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from authority import check
from low import check as low_masks
from force import verify as force_pairs
from witness import read as integer
base=Path(__file__).resolve().parents[1]/'certificates'
def unique(pairs):
    obj=dict(pairs);assert len(obj)==len(pairs)
    return obj
def read(name):return json.loads((base/name).read_bytes(),object_pairs_hook=unique)
grid=tuple(1<<j for j in range(9))
def gate_check(w,program,cost):
    bank=set(grid);assert len(program)==cost
    for x,y,z in program:
        assert x in bank and y in bank and z==x^y and z and z not in bank
        bank.add(z)
    assert set(w)<=bank
def no_tape(w,n):
    goals=set(w)-set(grid)
    free=n-len(goals)
    if free<0:return True
    def visit(available,left):
        while True:
            add={x^y for x in available for y in available}&(goals-available)
            if not add:break
            available|=add
        if goals<=available:return False
        if left==0:return True
        others={x^y for x in available for y in available if x!=y}-available
        return all(visit(available|{r},left-1) for r in others)
    return visit(set(grid),free)
def valid(t):
    assert len(t)==23 and all(len(a)==3 and 0<min(a)<=max(a)<512 for a in t)
    basis=[[j for j in range(9)if x>>j&1] for x in range(512)]
    actual=set()
    for u,v,w in t:
        for q in product(basis[u],basis[v],basis[w]):
            if q not in actual:actual.add(q)
            else:actual.remove(q)
    assert actual=={(3*i+r,3*r+j,3*i+j) for i,j,r in product(range(3),repeat=3)}
def table(x,y,flip=False):
    z=[0]
    for i,j in product(range(3),repeat=2):
        unit=1<<(3*y[j]+x[i] if flip else 3*x[i]+y[j])
        z.extend([k|unit for k in z])
    assert sorted(z)==list(range(512))
    return z
perms=list(permutations(range(3)))
trans=table((0,1,2),(0,1,2),True)
rel={(i,j):table(i,j) for i,j in product(perms,repeat=2)}
def roster_bridge(path):
    # Parse rather than regenerate the literal input lists in the kernel interface.
    t=(Path(__file__).resolve().parents[1]/'formal/Roster.lean').read_text()
    a=json.loads((path/'roster.json').read_text())
    b=json.loads((path/'long-rows.json').read_text())
    for name,wanted in [('shortRows',[x['words']for x in a]),
                        ('longRows',b)]:
        assert t.count('def '+name+' :')==1
        rows=t.split('def '+name+' :',1)[1].split(':= [',1)[1].split(chr(10)+']',1)[0]
        lines=[s.strip().removesuffix(',')for s in rows.splitlines() if s.strip()]
        actual=[]
        for s in lines:
            assert s.startswith('⟨[') and s.endswith(']⟩')
            data=json.loads('['+s[1:-1]+']')
            assert all(type(v)is int for v in data[0])
            assert data[1]==sorted(set(data[0])-set(grid))
            actual.append(data[0])
        assert actual==wanted
    print('The 32 short rows and eight long rows in Lean match the concrete lists.')

def run():
    check()
    from seven_planes import check as plane_test
    plane_test()
    signed=integer()
    assert json.loads(json.dumps(signed))==read('integer.json')
    print('23 product signed upper program and 729 integer coefficients passed.')
    roster=read('roster.json')
    seen=set()
    for i,r in enumerate(roster):
        w=r['words'];t=r['terms'];valid(t)
        assert len(w)==23 and sorted(w)==w==[a[2]for a in t] and i==r['id']
        gate_check(w,r['program'],13);assert no_tape(w,12)
        copies={tuple(sorted(m[z] for z in w)) for m in rel.values()}
        copies|={tuple(sorted(m[trans[z]] for z in w)) for m in rel.values()}
        assert len(copies)==72 and not seen&copies
        seen|=copies
    assert len(roster)==32 and len(seen)==2304
    print('32 witnessed 13-XOR legs, 2304 disjoint ordinary placements, all budget-12 tests fail.')
    valid(signed['binary_terms'])
    rows=read('long-rows.json')
    assert len(rows)==8 and rows[0]==rows[3] and len(set(map(tuple,rows)))==7
    for w in rows:
        assert len(w)==23 and sorted(w)==w and all(type(x) is int and 0<x<512 for x in w)
        assert len(set(w)-set(grid))==16
    roster_bridge(base)
    force_pairs(base)
    low_masks(base/'low-413.tsv')
    print('PASS small certificates including the pair implication for the 32 rows. Single-leg coverage is separate.')
if __name__=='__main__':run()
