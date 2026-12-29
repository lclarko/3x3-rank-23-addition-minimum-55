"""Failing control on the type-478 and axis generators. Only the explicit input-length guard changes."""
from pathlib import Path
import sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B -IS')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from jobs import root,here,Jobs
def missing(f,g):
    def rows(x):
        r=x.read_bytes().splitlines(keepends=True)
        assert all(k.endswith(b'\n')for k in r) and len(r)==len(set(r)) and r
        return set(r)
    a=rows(f);b=rows(g)
    assert b<=a
    return sorted(a-b)
def omission(j,d):
    out=j.out/'rank-two-only';out.mkdir()
    reduced=out/'seed16.tsv';high=low=0
    with (d/'seed16.tsv').open('rb')as src,reduced.open('xb')as dest:
        for line in src:
            k=line.split()
            assert len(k)==47 and line.endswith(b'\n') and int(k[3])>0
            if int(k[4]):dest.write(line);high+=1
            else:low+=1
    assert (high,low)==(87207,15)
    for name in ('axis','project478'):
        code=(here/(name+'.cpp')).read_bytes()
        assert code.count(b'87222')==1
        src=out/(name+'.cpp')
        src.write_bytes(code.replace(b'87222',b'87207'))
        exe='drop-'+name
        j.call('build-'+exe,60,j.env.get('CXX','c++'),'-O3','-std=c++20','-I',here,src,'-o',j.bin/exe)
        j.native(exe,360,d/'original.tsv',d/'planes.tsv',reduced,out if name=='axis' else out/'pure.tsv')
    for name,n in [('pure',79),('axis19',0),('axis3',228)]:
        p=name+'.tsv'
        omitted=missing(d/p,out/p)
        assert len(omitted)==n
        (out/('missing-'+p)).write_bytes(b''.join(omitted))
        print(name,'lost after dropping rank-one seeds',len(omitted),flush=True)
    # Check every affected question, including the zero-answer ones, against the union routing.
    missing19=set((out/'missing-pure.tsv').read_text().splitlines())
    found=set()
    for p in sorted((d/'blocks').iterdir()):
        if not p.name.startswith('478.'):continue
        marked={}
        with (p/'front.tsv').open()as f:
            for l,line in enumerate(f):
                k,mode,source,w=line.split(' ',3)
                key=k+' '+w.rstrip('\n')
                if key in missing19:
                    assert key not in found and source=='4'
                    found.add(key);marked[l]=[0,0]
        with (p/'report.tsv').open()as f:
            for l,row in enumerate(f):
                k,num,anchor,n,leaves,retained=map(int,row.split())
                assert num==l
                if l in marked:marked[l]=[leaves,retained]
        with (p/'n.tsv').open()as f:
            affected={idx for idx,line in enumerate(f) if int(line.split()[1]) in marked}
        assert len(affected)==sum(y[1] for y in marked.values())
        with (p/'two.tsv').open()as f:
            assert all(int(line.split()[1]) not in affected for line in f)
        with (out/'affected.tsv').open('a')as f:
            for l,(leaves,retained) in marked.items():print(p.name,l,leaves,retained,file=f)
    assert found==missing19 and len(found)==79
    data=[row.split() for row in (out/'affected.tsv').read_text().splitlines()]
    print('Removed questions in final union',len(data),'normalized leaves',sum(int(r[2])for r in data),
          'retained grouped solutions',sum(int(r[3])for r in data))
if __name__=='__main__':omission(Jobs(Path(sys.argv[2])),Path(sys.argv[1]).resolve())
