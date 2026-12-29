"""Parse the new square census. Check finite identities without external data."""
from pathlib import Path
import sys
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode

def census(folder: Path):
    representatives=[]
    cases=[]
    seen=set()
    nodes=leaves=count=0
    positive=set()
    for line in (folder/'square.tsv').read_text().splitlines():
        kind,*tokens=line.split()
        nums=tuple(map(int,tokens))
        if kind=='C':
            assert not cases and len(nums)==15 and nums[0]==len(representatives)
            w=nums[1:12]
            assert list(w)==sorted(w) and min(w)>0 and max(w)<16
            assert not representatives or representatives[-1]<w
            representatives.append(w)
            nodes+=nums[-3];leaves+=nums[-2];count+=nums[-1]
            if nums[-2]:positive.add(w)
        else:
            assert kind=='F' and len(nums)==11 and nums not in seen
            assert not seen or last<nums
            last=nums
            seen.add(nums)
            w,u,v=zip(*[(p>>12,(p>>6)&63,p&63) for p in nums])
            assert min(u+v)>0 and w in positive
            for a in range(6):
                for b in range(6):
                    r=0
                    for x,y,z in zip(u,v,w,strict=True):
                        if (x>>a)&(y>>b)&1:r^=z
                    assert r==(1<<(2*(a//3)+b//3) if a%3==b%3 else 0)
            cases.append((representatives.index(w),*(p&4095 for p in nums)))
    assert len(representatives)==349 and len(positive)==12 and len(seen)==count==504
    assert nodes==23691 and leaves==4806
    assert {representatives[r[0]] for r in cases}==positive
    return representatives,cases
