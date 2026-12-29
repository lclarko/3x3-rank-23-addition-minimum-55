"""Read only the released definitions. Output the solver table and the exact external premise list."""
from pathlib import Path
from hashlib import sha256
from ast import literal_eval
import re,sys
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
root=Path(__file__).resolve().parents[1]/'formal'
def digest(p):return sha256(p.read_bytes()).hexdigest()
def manifest(p):
    result={}
    for line in p.read_text().splitlines():
        h,rel=line.split('  ',1)
        assert len(h)==64 and rel not in result and '..' not in Path(rel).parts and not Path(rel).is_absolute()
        result[rel]=h
    return result
def public():
    assert digest(root/'PUBLIC.sha256')=='5fa5f4a46c19da793626c2df64b12b539d17b4ed151d5d7f2a8016521aaf21af'
    full=manifest(root/'PUBLIC.sha256')
    imports=manifest(root/'imports.sha256')
    assert len(imports)==106 and set(imports)=={p.relative_to(root/'edition').as_posix() for p in (root/'edition').rglob('*.lean')}
    for p,h in imports.items():assert digest(root/'edition'/p)==h==full['evidence/proof/'+p],p
    for name in ('RIGHTS.md','evidence/proof/AddLB/LICENSE','evidence/bounds/LICENSE'):
        assert digest(root/'notices'/name)==full[name]
    return list(imports)
def original():
    d=root/'edition'/'Mission53'
    x=(d/'Original.lean').read_text().split('def rows : List BoundRow := [',1)[1].split('⟩]',1)[0]+'⟩'
    rows=literal_eval('['+x.replace('⟨','(').replace('⟩',')')+']')
    assert len(rows)==496
    for i,(idx,b,lower,cap) in enumerate(rows):
        assert idx==i and 0<=lower<=23 and 0<=cap<=23-lower
        assert all(type(x)==int and 0<x<512 for x in b)
        assert len(set(b))==len(b)
    source=(d/'CoverTable.lean').read_text()
    ids=literal_eval(re.findall(r'^def cited : List Nat := (\[.*\])$',source,re.M)[0])
    assert ids==sorted(set(ids)) and len(ids)==168 and 321 in ids
    assert 'def sources : List Nat := cited.erase 321' in (d/'QTransfer.lean').read_text()
    ids.remove(321)
    return rows,ids
def make(out):
    files=public()
    rows,ids=original()
    with (out/'original.tsv').open('x') as f:
        for i,b,lower,cap in rows:print(i,cap,len(b),*b,lower,file=f)
    with (out/'premises.tsv').open('x') as f:
        for i in ids:
            _,b,lower,cap=rows[i]
            print(i,lower,len(b),*b,file=f)
    print(len(files),'released modules match v1,',len(rows),'condition spaces,',len(ids),'assumed inequalities')
if __name__=='__main__':make(Path(sys.argv[1]))
