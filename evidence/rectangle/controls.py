"""Two deliberately insufficient tests, and a concrete 23-term identity attaining both bounds."""
from itertools import product
from pathlib import Path
from operator import xor
from functools import reduce
from hashlib import sha256
import json,sys
if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.no_site):
    raise SystemExit("Use -B -IS with assertions enabled")

def outer(a,b):
    return sum((b<<(3*i))for i in range(3)if a>>i&1)

def trace_only():
    # All four C_i use different left and right directions. Their sum can
    # equal the diagonal-block sum of a single term.
    p=(1,2,4,7)
    lhs=reduce(xor,(outer(a,a)for a in p))
    rhs=outer(5,6)^outer(6,5)
    assert lhs==rhs!=0
    # The (1,2) block of that singleton is 5*5^t. It is not in the span
    # of these four C_i, irrespective of which projections were used.
    combos={reduce(xor,(outer(a,a)for i,a in enumerate(p)if mask>>i&1),0)for mask in range(16)}
    assert len(combos)==16 and outer(5,5) not in combos
    print('Trace only accepts a false match. The off-diagonal test rejects it.')

def line_only():
    # Nonzero A supported on the first column. Directions b=1,3,5 all
    # pair to one with that line. The six terms do realize the restriction.
    N=[(outer(u,b),outer(1,c),outer(u,c))for u in (1,2)for b,c in zip((1,3,5),(1,2,4))]
    for i,j in product((0,3),range(9)):
        w=reduce(xor,(z for x,y,z in N if x>>i&1 and y>>j&1),0)
        target=(1<<(i+j))if j<3 else 0
        assert w==target
    assert all(v<8 for _,v,_ in N)
    print('At right support one, three distinct directions are possible. Killing that B row removes all six terms.')

def witness():
    raw=Path(__file__).with_name('attainment.json').read_bytes()
    assert sha256(raw).hexdigest()=='4cf7add5cf586bfe95cb8720c8832635de541c71a3e429a33931a0ae8e27ead3'
    q=json.loads(raw)
    t=q['terms']
    assert len(t)==23 and all(len(row)==3 and all(0<x<512 for x in row)for row in t)
    for i,j,k in product(range(9),repeat=3):
        v=sum((a>>i)&(b>>j)&(c>>k)&1 for a,b,c in t)
        assert (v&1)==(i%3==j//3 and i//3==k//3 and j%3==k%3)
    s={1<<i for i in range(9)}
    for a,b,c in q['program']:
        assert a in s and b in s and a^b==c and c and c not in s
        s.add(c)
    assert len(q['program'])==13
    output=sorted(y for _,_,y in t)
    assert output==q['words'] and set(output)<=s
    assert [x for x in output if x<8]==[1,1,2,2,4,4]
    assert [x for x in output if x<4]==[1,1,2,2]
    if len(sys.argv)==2:
        payload=(Path(sys.argv[1])/'certificates/roster.json').read_bytes()
        assert sha256(payload).hexdigest()=='ae4fba893200a6490408732bf8fcf78b7a71ae2ee34aca6e77eac2ff6ad0d204'
        assert json.loads(payload)[0]==q
    print('All 729 binary entries, 23 active slots, a thirteen-gate tape, and simultaneous equality at six and four.')
if __name__=='__main__':
    if len(sys.argv) not in (1,2):raise SystemExit("Usage: controls.py [proof55]")
    trace_only()
    line_only()
    witness()
