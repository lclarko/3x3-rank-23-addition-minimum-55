"""Offline replay of the wire argument, standalone apart from CPython and the pinned Lean toolchain."""
from pathlib import Path
import argparse,hashlib,os,re,shutil,sys
if not (__debug__ and sys.flags.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site):
    raise SystemExit('Use -B -IS, assertions on.')
base=Path(__file__).resolve().parent

def digest(p):
    with p.open("rb")as f:return hashlib.file_digest(f,"sha256").hexdigest()

def admit():
    contents={}
    for p in base.rglob('*'):
        assert not p.is_symlink()
        if p.is_dir():continue
        assert p.is_file()
        name=p.relative_to(base).as_posix()
        if name!='CHECKS.sha256':contents[name]=digest(p)
    actual=''.join(h+'  '+k+'\n' for k,h in sorted(contents.items()))
    index=base/'CHECKS.sha256'
    assert actual.encode()==index.read_bytes()
    assert contents['AddLB/Basic.lean']=='235d8b1c8483c396b7a2194a4d415a71077ce2e4f0e158e9fb3f0063589ce121'
    assert contents['AddLB/SLP.lean']=='3d8e358760790ace87cc3e4f8c473134c824e4e6309f18f1a03e9db245e6f420'
    assert contents['src/jobs.py']=='32384ede23400e44bccc1612a31b42d404ced14701ccde465302fdea37d74e7a'
    return digest(index)

claims={'intersection','isolated','sparse','packing','Zone.small_collision','Zone.three_collision',
        'triangle_bound','triangle_at_twenty','must_repeat','triple_start','Face.collision','Face.three_doubles'}
sources=['AddLB/Basic','AddLB/SLP','Signal','Isolated','Packing','Zone','Doubles','Triangle','Admission']

def run(path,tools):
    os.umask(0o077)
    identity=admit()
    print('Entry inventory',identity,flush=True)
    sys.path.insert(0,str(base/'src'))
    from jobs import Jobs
    j=Jobs(path)
    o=j.out
    if tools:
        t=tools.resolve()
        lean=t/'lean'
        kernel=t/'leanchecker'
        assert lean.is_file() and kernel.is_file()
        env={'LEAN_PATH':str(o),'LEAN_NUM_THREADS':'1','PATH':str(t)+':'+j.env['PATH']}
        version=j.call('lean-version',15,lean,'--version',env=env).read_text()
        assert 'version 4.36.0,' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version
        (o/'AddLB').mkdir()
        seen=set()
        for stem in sources:
            src=stem+'.lean'
            obj=stem+'.olean'
            label='compile-'+stem.replace('/','.')
            shutil.copyfile(base/src,o/src)
            p=j.call(label,60,lean,'-j1','-s65536','-R','.','-o',obj,src,cwd=o,env=env)
            text=p.read_text()+(j.logs/(label+'.err')).read_text()
            assert (o/obj).stat().st_size>0
            assert not any(x in text for x in ('error:',"uses 'sorry'",'sorryAx'))
            if not stem.startswith('AddLB/'):assert 'warning:' not in text
            for th,axioms in re.findall(r"'Signal\.([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",text):
                assert th in claims-seen
                seen.add(th)
                assert {v.strip() for v in axioms.split(',')}<={'propext','Classical.choice','Quot.sound'}
        assert seen==claims
        j.call('kernel',100,kernel,'--fresh','Admission',cwd=o,env=env)
        print('PASS kernel replay. Nine modules, twelve declarations checked.',flush=True)
    else:print('Finite checks only. No Lean result requested.',flush=True)
    out=j.call('sweep',90,sys.executable,'-B','-IS',base/'sweep.py')
    print(out.read_text(),end='')
    assert admit()==identity
    print('PASS unchanged inventory',identity)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('work',type=Path,help='new output directory')
    a.add_argument('--lean-bin',type=Path,help='directory containing Lean 4.36.0 and leanchecker, required for kernel replay')
    options=a.parse_args()
    run(options.work,options.lean_bin)
