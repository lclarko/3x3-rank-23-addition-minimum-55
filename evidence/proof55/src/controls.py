"""Build explicit exhaustive-test fixtures and attack the output-to-question ledger."""
import json,sys,contextlib,io,shutil
from itertools import product
from collections import Counter
from pathlib import Path
if not __debug__ or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B with assertions')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ledger import traversal,read
from jobs import verify,inventory,encode
from singles import mm
def must_fail(name,function):
    try:function()
    except (AssertionError,ValueError,StopIteration):
        print(name,'detected')
        return
    raise AssertionError('mutation was accepted: '+name)
def fixture(d,records):
    with (d/'fixtures.tsv').open('x')as f:
        for eid in (26,2):
            t=records[eid]['terms'];mm(t)
            group=Counter(w for u,v,w in t)
            pair=sorted(x for x,n in group.items() if n==2)
            assert len(pair)==(2 if eid==26 else 3)
            v=set(pair)
            sel=next(h for h in range(1,512) if [(x&h).bit_count()%2 for x in pair]==[1]+[0]*(len(pair)-1))
            tail=[x for x in t if x[2] not in v]
            inside=next(x for x in t if x[2]==pair[0])
            for a,b,kind in ((0,0,2),(*inside[:2],1)):
                print(len(tail),sel,a,b,kind,*(c for r in tail for c in r),file=f)
def runner(d,work):
    work.mkdir()
    records=json.loads((d/'end/roster.json').read_bytes())
    fixture(work,records)
    log=d/'solve414.tsv';groups=d/'g414.tsv'
    source=list(read(d/'a414.tsv'))
    q=[(j,x[1:])for j,x in enumerate(source)]
    assert len(q)==17 and groups.stat().st_size==0
    def check(r,p,g):
        with contextlib.redirect_stdout(io.StringIO()):
            traversal(r,p,g,414,17,'fault')
    check(q,log,groups)
    m=work/'mutant.tsv'
    records_no=log.read_bytes().splitlines(keepends=True)
    m.write_bytes(b''.join(records_no[1:]))
    must_fail('missing negative question',lambda:check(q,m,groups))
    m.write_bytes(b''.join(records_no[:1]+records_no[:-1]))
    must_fail('duplicated negative question',lambda:check(q,m,groups))
    m.write_bytes(log.read_bytes()[:-1])
    must_fail('truncated ledger',lambda:check(q,m,groups))
    # Mismatch on an actual retained dyad solution.
    rows=list(read(d/'a416.tsv'));answers=d/'g416.tsv'
    x=answers.read_bytes()
    s,rest=x.split(b'\n',1)
    w=s.split();w[3]=str(int(w[3])^1).encode()
    m.write_bytes(b' '.join(w)+b'\n'+rest)
    must_fail('changed dyad',lambda:traversal(((j,z[1:]) for j,z in enumerate(rows)),d/'solve416.tsv',m,416,17,'bad'))
    p=work/'admission';p.mkdir()
    a=p/'front.tsv';ref=work/'admission.sha256'
    src=d/'blocks/482.00/front.tsv'
    shutil.copyfile(src,a)
    ref.write_text(encode(inventory(p)));assert verify(p,ref)==1
    a.write_bytes(a.read_bytes()[:-2])
    must_fail('last list truncated',lambda:verify(p,ref))
    a.write_bytes(src.read_bytes());(p/'extra.tsv').write_bytes(b'')
    must_fail('extra evidence file',lambda:verify(p,ref))
    t=records[0]['terms']
    mm(t)
    for i,j in product(range(23),repeat=2):
        if t[i][0]!=t[j][0] and t[i][1:]!=t[j][1:]:
            t[i][0],t[j][0]=t[j][0],t[i][0]
            break
    must_fail('unmatched full-term permutation',lambda:mm(t))
    print('control fixtures complete')
if __name__=='__main__':runner(*map(Path,sys.argv[1:]))
