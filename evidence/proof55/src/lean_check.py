"""Rebuild only the Lean source closure used by the endpoint. The external numerical proofs are separate."""
from pathlib import Path
import re,shutil,sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B -IS')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from jobs import Jobs,root
from input import public
from authority import check
modules=('Emitter','Execute','Column','Program','Cells','Equivalence','Conjuncts','SourceBridge','Checks')
new=('WireBound','Roster','Optimal','Cited55')
claims=('Price55.short_ok','Price55.long_ok','Price55.floor22','Price55.floor23',
        'Price55.pair_lower','Price55.sum_lower','Price55.operational','Price55.optimal',
        'Cited.from_twelve','Cited.source_iff',
        'Price55.by_citation','Price55.via_twelve')
def axiom_check(text):
    got={}
    for th,axioms in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",text):
        items=set(t.strip() for t in axioms.split(','))
        if th in claims:got[th]=items
    for key in claims:
        assert key in got and got[key]<={'propext','Classical.choice','Quot.sound'},(key,got.get(key))
    assert 'sorryAx' not in text and 'uses \x27sorry\x27' not in text
    print('Axiom reports for',len(got),'declarations use only the standard logical axioms')
def run(j,bin_path):
    check()
    d=root/'formal';out=j.out
    bin_path=bin_path.resolve()
    lean=bin_path/'lean';kernel=bin_path/'leanchecker'
    assert lean.is_file() and kernel.is_file()
    env={'LEAN_PATH':str(out),'LEAN_NUM_THREADS':'1','PATH':str(bin_path)+':'+j.env['PATH']}
    version=j.call('lean-version',15,lean,'--version',env=env).read_text()
    print(version.strip(),flush=True)
    assert 'version 4.36.0,' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version
    steps=[(d/'edition'/p,Path(p))for p in public()]
    steps += [(d/'bounds/lean'/(p+'.lean'),Path(p+'.lean')) for p in modules]
    steps += [(d/(p+'.lean'),Path(p+'.lean')) for p in new]
    assert len(steps)==len(set(p for _,p in steps))==119
    reports=[]
    for src,path in steps:
        name='lean-'+str(path.with_suffix('')).replace('/','.')
        target=out/path
        target.parent.mkdir(parents=True,exist_ok=True)
        assert not target.exists()
        shutil.copyfile(src,target)
        logfile=j.call(name,295,lean,'-j1','-s65536','-R','.','-o',path.with_suffix('.olean'),path,cwd=out,env=env)
        assert target.with_suffix('.olean').stat().st_size>0
        text=logfile.read_text()+(j.logs/(name+'.err')).read_text()
        assert 'error:' not in text and 'sorryAx' not in text
        reports.append(text)
    whole='\n'.join(reports)
    axiom_check(whole)
    lines=[line for line in whole.splitlines() if any(("'"+th+"'") in line for th in claims)]
    (j.path/'claims.log').write_text('\n'.join(lines)+'\n')
    j.call('kernel',590,kernel,'--fresh','Cited55',cwd=out,env=env)
    # Require the two expected negatives to fail specifically in the stated finite proof.
    for p in ('WrongAddress','WrongOutput'):
        f=p+'.lean'
        shutil.copyfile(d/'bounds/fault'/f,out/f)
        log=j.call('negative-'+p,65,lean,'-j1','-s65536','-R','.',f,cwd=out,env=env,expected=1)
        message=log.read_text()+(j.logs/('negative-'+p+'.err')).read_text()
        assert f+':' in message and 'error:' in message and 'decide' in message and 'false' in message.lower(),message[:500]
    print('PASS 106 v1 modules, nine citation modules and four local modules, fresh kernel replay and two failing controls.')
if __name__=='__main__':run(Jobs(Path(sys.argv[1])),Path(sys.argv[2]))
