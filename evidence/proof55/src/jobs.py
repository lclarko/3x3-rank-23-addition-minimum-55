"""Sequential, fail-closed POSIX child execution in a fresh work directory."""
import contextlib, datetime, hashlib, json, os, resource, signal, subprocess, sys, time
from pathlib import Path
if not __debug__ or not (sys.flags.dont_write_bytecode and sys.flags.isolated):
    raise SystemExit('Use CPython with -B -IS, no optimization')
here=Path(__file__).resolve().parent
root=here.parent
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def inventory(folder):
    assert not folder.is_symlink()
    result={}
    for p in sorted(folder.rglob('*')):
        assert not p.is_symlink()
        if p.is_file():result[p.relative_to(folder).as_posix()]=digest(p)
        else:assert p.is_dir()
    return result
def encode(s):
    return ''.join(f'{v}  {p}\n' for p,v in sorted(s.items()))
def verify(folder,reference):
    a=inventory(folder)
    expected={}
    for line in reference.read_text().splitlines():
        d,name=line.split('  ',1)
        assert len(d)==64 and name not in expected
        expected[name]=d
    changed=[p for p in (a.keys()|expected.keys()) if a.get(p)!=expected.get(p)]
    assert not changed,('Missing, additional or changed files',sorted(changed)[:12])
    return len(a)
def interrupt(signum,frame):
    raise SystemExit(128+signum)
class Jobs:
    def __init__(self,path):
        os.umask(0o077)
        for event in (signal.SIGTERM,signal.SIGHUP):signal.signal(event,interrupt)
        self.path=path.resolve()
        assert sys.version_info >= (3,11) and self.path!=root and root not in self.path.parents
        self.path.mkdir()
        self.logs=self.path/'logs'; self.out=self.path/'out'
        self.bin=self.path/'bin'
        tmp=self.path/'scratch'
        for x in (self.logs,self.out,self.bin,tmp):x.mkdir()
        self.env=os.environ.copy()
        self.env.update(TMPDIR=str(tmp),XDG_CACHE_HOME=str(tmp),CLANG_MODULE_CACHE_PATH=str(tmp/'modules'),
                        HOME=str(tmp),PYTHON_JIT='0',PYTHONDONTWRITEBYTECODE='1',
                        LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',
                        VECLIB_MAXIMUM_THREADS='1')
        print('Python',sys.version,sys.executable,'assertions',__debug__,'single child',flush=True)
    def call(self,label,seconds,*args,cwd=None,output=None,env=None,expected=0):
        assert 1<=seconds<=600 and expected in (0,1) and (not expected or label in ("negative-WrongAddress","negative-WrongOutput"))
        exe=list(map(str,args))
        def bound():
            resource.setrlimit(resource.RLIMIT_CORE,(0,0))
            resource.setrlimit(resource.RLIMIT_CPU,(seconds,seconds+2))
            resource.setrlimit(resource.RLIMIT_FSIZE,(100<<20,100<<20))
        cwd=cwd or self.path
        target=output or self.logs/(label+'.out')
        stderr=self.logs/(label+'.err')
        print('Starting',label,flush=True)
        t=time.monotonic()
        stamp=datetime.datetime.now(datetime.UTC).isoformat()
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
        with target.open('xb') as outf,stderr.open('xb') as errf:
            proc=subprocess.Popen(exe,cwd=cwd,env=self.env|(env or {}),stdin=subprocess.DEVNULL,
                                  stdout=outf,stderr=errf,start_new_session=True,preexec_fn=bound)
            timeout=False
            try:
                rc=proc.wait(timeout=seconds+10)
            except BaseException as e:
                with contextlib.suppress(ProcessLookupError):os.killpg(proc.pid,signal.SIGKILL)
                rc=proc.wait()
                if not isinstance(e,subprocess.TimeoutExpired):raise
                timeout=True
            if rc!=expected:
                # The immediate process can fail while a descendant is still alive.
                with contextlib.suppress(ProcessLookupError):os.killpg(proc.pid,signal.SIGKILL)
        used=resource.getrusage(resource.RUSAGE_CHILDREN)
        d=dict(utc=stamp,name=label,argv=exe,dir=str(cwd),rc=rc,expected=expected,timeout=timeout,cpu_limit=seconds,wall_limit=seconds+10,
               elapsed=round(time.monotonic()-t,4),cpu=round(used.ru_utime+used.ru_stime-before.ru_utime-before.ru_stime,4),
               peak_children_rss=used.ru_maxrss,stdout=str(target.relative_to(self.path)),sha256=digest(target),err_sha256=digest(stderr))
        with (self.path/'jobs.jsonl').open('a') as log:print(json.dumps(d,sort_keys=True,separators=(',',':')),file=log)
        if rc!=expected or timeout:
            print('FAILED',label,'rc',rc,'timeout',timeout,'see',stderr,'and',target,file=sys.stderr)
            with stderr.open('rb') as errf:
                errf.seek(max(0,stderr.stat().st_size-1600))
                print(errf.read().decode(errors='replace'),file=sys.stderr)
            raise SystemExit(1)
        print('Finished',label,d['elapsed'],'seconds',flush=True)
        return target
    def py(self,name,seconds,*args,label=None):
        return self.call(label or name,seconds,sys.executable,'-B','-IS',here/(name+'.py'),*args)
    def compile(self,name):
        self.call('build-'+name,90,self.env.get('CXX','c++'),'-O3','-std=c++20','-Wall','-Wextra','-pedantic',
                  here/(name+'.cpp'),'-o',self.bin/name)
    def native(self,name,seconds,*args,label=None,output=None):
        return self.call(label or name,seconds,self.bin/name,*args,output=output)
