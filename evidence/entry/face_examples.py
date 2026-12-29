"""Exercise the hypotheses, multiplicities and all extensions on concrete multiplication tapes."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import json,hashlib,sys
if not (__debug__ and sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode):
    raise SystemExit("Use -B -IS with assertions enabled")

def span(xs):
    S={0}
    for a in xs:S|={e^a for e in S}
    return S

def trials(w,D):
    o=[x for x in w if x not in D]
    images=defaultdict(list)
    for x in o:images[min(x^y for y in D)].append(x)
    assert len(o)==len(set(o))
    keys=[(k,v)for k,v in images.items() if len(v)>1]
    assert keys and all(k for k,v in images.items())
    assert all(x^y in D for _,q in keys for x,y in combinations(q,2))
    return keys

def wire(V,D):
    A=V&D;B=V-D
    red={x^y for x in B for y in B}&A
    assert span(A)==D and span(red)==D&span(B)

def tensor(terms):
    for i,j in product(range(9),repeat=2):
        w=0
        for x,y,z in terms:
            if x>>i&1 and y>>j&1:w^=z
        assert w==(1<<(3*(i//3)+j%3) if i%3==j//3 else 0)

def run(root):
    r=(root/'certificates/roster.json').read_bytes()
    assert hashlib.sha256(r).hexdigest()=='ae4fba893200a6490408732bf8fcf78b7a71ae2ee34aca6e77eac2ff6ad0d204'
    rows=json.loads(r)
    assert len(rows)==32
    ex=Counter();cross=Counter()
    examples=[]
    for k,r in enumerate(rows):
        w=r['words']
        assert k==r['id'] and len(w)==23 and w==sorted(t[2]for t in r['terms'])
        tensor(r['terms'])
        V={2**i for i in range(9)}
        for x,y,t in r['program']:
            assert x in V and y in V and (x^y)==t and t and t not in V
            V.add(t)
        assert len(V)==22 and set(w)<=V
        counts=Counter(w);p=[x for x,v in counts.items() if v==2]
        e=len(p)
        assert e==r['excess'] and max(counts.values())==2
        ex[e]+=1
        if e==2:
            K=span(p);wire(V,K)
            assert len(K)==4 and sum(x in K for x in w)==4
            choices=trials(w,K)
            cross['planes',len(choices)]+=1
            assert all(len(ls)==2 for _,ls in choices)
            for val,_ in choices:
                H=span(p+[val])
                assert len(H)==8 and sum(x in H for x in w)==6
                wire(V,H)
                cross['extensions',len(trials(w,H))]+=1
        if e==3:
            H=span(p);wire(V,H)
            assert len(H)==8 and sum(x in H for x in w)==6
            cross['three doubles',len(trials(w,H))]+=1
        if e==4:
            assert len(span(p))==16
            for trip in combinations(p,3):
                H=span(trip);wire(V,H)
                assert len(H)==8 and sum(x in H for x in w)==6
                q,=set(p)-set(trip)
                assert q not in H and counts[q]==2
                cross['four doubles',0]+=1
        for x in p:
            # Incorrectly impose a distinct-value collision at every doubled
            # point, even when not all repeated values lie in the space.
            if not any(a^b==x for a,b in combinations(set(w)-{x},2)):examples.append((k,x))
    print('All tensor and tape checks passed.',dict(ex),dict(cross))
    print('Distinct-value collision can fail if another repeat remains outside.',len(examples),'examples',examples[:10])
    assert ex=={2:3,3:21,4:8}
    assert examples
run(Path(sys.argv[1]))
