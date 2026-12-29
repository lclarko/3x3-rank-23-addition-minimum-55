"""Source-level comparison. The cited numerical proofs remain external."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import ast,csv,re,sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:raise SystemExit("Use -B -IS")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from input import public,original,digest,manifest,root
a=root/'authority'
b=root/'bounds'
archive='1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0'
def check():
    public()
    published=manifest(root/'PUBLIC.sha256')
    for p in b.rglob('*'):
        if p.is_file():assert digest(p)==published['evidence/bounds/'+p.relative_to(b).as_posix()]
    assert digest(a/'EXCERPTS.sha256')=='ae6c4a585cdb496d0198bea7ba485c3e1f103235e12136168483e8a595dd79ed'
    sources=manifest(a/'EXCERPTS.sha256')
    assert len(sources)==8
    for name,h in sources.items():assert digest(a/name)==h
    table,selected=original()
    wang=(a/'FullTable_02_Wang.lean').read_text().splitlines()
    address={}
    for n,row in enumerate(wang,1):
        m=re.fullmatch(r'\s*(\[.*\]),?\s+-- (\d+)\s*',row)
        if m:
            i=int(m[2]);v=ast.literal_eval(m[1])
            assert i==len(address) and v==table[i][1]
            address[i]=n
    assert len(address)==496
    th=(a/'FullTable_03_Theorems.lean').read_text().splitlines()
    names=set()
    with (b/'cited167.tsv').open() as f:rows=list(csv.DictReader(f,delimiter='\t'))
    assert [int(r['index'])for r in rows]==selected
    for row in rows:
        k=int(row['index'])
        i,base,n,_=table[k]
        assert len(base)==int(row['dimension']) and n==int(row['lower_bound'])
        assert base==list(map(int,row['condition_basis_masks'].split(',')))
        assert address[k]==int(row['FullTable_02_Wang_line'])
        line=int(row['FullTable_03_Theorems_line'])-1
        component=row['component']
        assert component in ('TableExactly','TableAtLeast')
        hits=re.findall(r'(TableAtLeast|TableExactly) \(conditions_of_element (\d+)\) (\d+)',th[line])
        assert hits==[(component,str(i),str(n))]
        parent=next(l for l in reversed(th[:line]) if l.startswith('theorem ')).split()[1]
        assert row['result']=='FullTable.'+parent
        names.add(parent)
    assert len(names)==12 and not set(selected)&{303,321,492,495}
    print('496 condition bases, 167 selected numerical conjuncts and exact line addresses in 12 published statements.')
    print('This checks correspondence, without rebuilding the cited Mathlib development.')
def full(path,out):
    assert digest(path)==archive
    with ZipFile(path)as z:
        for p,h in manifest(a/'EXCERPTS.sha256').items():
            assert sha256(z.read('lb22_zenodo/'+p)).hexdigest()==h
    # Public v1 programs first checked by the published manifest. No code from the ZIP is run.
    sys.path.insert(0,str(b))
    from extract import extract
    from index import render
    out.mkdir()
    for name,v in [('Emitter',extract(path)),('Conjuncts',render(path,root/'edition'))]:
        assert v==(b/'lean'/(name+'.lean')).read_bytes()
        with (out/(name+'.lean')).open('xb') as f:f.write(v)
    print('Re-extraction from the original archive produced the same binary emitter and theorem types.')
if __name__=='__main__':
    check()
    if len(sys.argv)>1:full(*map(Path,sys.argv[1:]))
