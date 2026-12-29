"""All unordered direct-output grids and the unique expansion in each."""
from itertools import combinations,product
from functools import cache
from pathlib import Path
import sys
assert __debug__ and sys.flags.dont_write_bytecode
def outer(x,y):
    return sum(y<<(3*i) for i in range(3) if (x>>i)&1)
frames=[x for x in combinations(range(1,8),3) if x[0]^x[1]^x[2]]
grids=[tuple(outer(x,y) for x in a for y in b) for a,b in product(frames,repeat=2)]
bits=[sum(1<<i for i in g) for g in grids]
assert len(set(bits))==784 and min(t.bit_count() for t in bits)==9

@cache
def index(grid):
    v={0:0}
    for i,x in enumerate(grid):
        v.update({s^x:t^(1<<i) for s,t in v.items()})
    assert len(v)==512
    return v
