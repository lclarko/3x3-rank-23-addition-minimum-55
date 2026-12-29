"""Recognition of a completed primary run. A successful inventory alone is insufficient."""
from pathlib import Path
import json
from jobs import digest,verify,root
def required():
    from plan import programs,ordinary,special,core,blocks
    names=['authority','input','compiler',*('build-'+p for p in programs),
           'atlas','early','square','paired','charts','bases','broad','broaden',
           'axis','axis_orbits','project478']
    for h in ordinary:names.extend([f'census{h}',f'solve{h}'])
    for h in special:names.extend([f'extra{h}',f'ssolve{h}'])
    names.extend(f'solve{h}' for h in core)
    names.extend(['three','three411','three413','front19','front-core','union19','triangle_audit'])
    for k,n,label in blocks():names.extend([label+'-group',label+'-final'])
    names.extend(['ledger','singles','match','force','witness','lean_data','controls','build-controls','oracles'])
    assert len(set(names))==len(names)
    return names
def unique(pairs):
    t=dict(pairs);assert len(t)==len(pairs);return t
def bad(x):raise ValueError(x)
def validate(path,issue=False):
    p=Path(path).resolve()
    record=p/'finite.complete.json'
    if not issue:
        assert record.is_file() and not record.is_symlink(),'A successfully completed finite replay is required'
    jobs=p/'jobs.jsonl'
    assert jobs.is_file() and not jobs.is_symlink()
    labels=required()
    with jobs.open()as f:
        for name,line in zip(labels,f,strict=True):
            assert line.endswith('\n')
            row=json.loads(line,object_pairs_hook=unique,parse_constant=bad)
            assert row['name']==name and row['expected']==row['rc']==0 and row['timeout'] is False
            for filename,h in [(row['stdout'],row['sha256']),('logs/'+name+'.err',row['err_sha256'])]:
                x=p/filename
                assert not Path(filename).is_absolute() and x==x.resolve() and x.is_relative_to(p)
                assert digest(x)==h,(name,filename)
    spec=root/'certificates/finite.sha256'
    assert (p/'out.sha256').read_bytes()==spec.read_bytes()
    n=verify(p/'out',spec)
    doc={'data_files':n,'finite_sha256':digest(spec),'jobs':len(labels),'jobs_sha256':digest(jobs),
         'package_sha256':digest(root/'CHECKS.sha256'),'result':'PASS','task':'finite'}
    value=json.dumps(doc,sort_keys=True,ensure_ascii=True,indent=2)+'\n'
    if issue:
        with record.open('x')as out:out.write(value)
    assert record.read_bytes()==value.encode('ascii'),'Incomplete or different finite replay'
    return n
