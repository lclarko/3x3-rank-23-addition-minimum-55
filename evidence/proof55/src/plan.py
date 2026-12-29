"""All jobs in the finite proof. The v1 table drives generation. The long rows enter only after matching, for comparison and Lean data."""
from jobs import root,inventory,encode,verify,digest
programs=('atlas','early','square','bases','broad','broaden','axis','axis_orbits','project478',
          'collisions','group17','three','front19','union19','group19','final19')
ordinary=(414,416,427,428,432)
special={414:252,427:252,428:268}
core=(411,413)
totals={478:62255,480:173170,481:398,482:2,483:287}
width=13000
def blocks():
    for k,n in totals.items():
        for j in range(0,n,width):
            yield k,min(width,n-j),f'{k}.{j//width:02d}'
def split(d):
    with (d/'all19.tsv').open() as src:
        for k,n,label in blocks():
            folder=d/'blocks'/label
            folder.mkdir()
            with (folder/'front.tsv').open('x') as f:
                for i in range(n):
                    line=next(src);assert line.startswith(f'{k} ') and line.endswith('\n')
                    f.write(line)
        assert next(src,None) is None
def initial(j,build):
    d=j.out
    j.py('authority',30)
    j.py('input',20,d)
    o=d/'original.tsv'
    j.call('compiler',10,j.env.get('CXX','c++'),'--version')
    for name in build:j.compile(name)
    j.native('atlas',90,o,d)
    j.native('early',120,d)
    j.native('square',70,output=d/'square.tsv')
    j.py('paired',30,d)
    j.py('charts',100,d)
    j.native('bases',130,d/'skip14.tsv',d/'seed16.tsv')

def foundation(j):
    initial(j,programs[:4])
    j.py("seven_planes",25)
    d=j.out
    for name,limit in (('reindex',125),('second_square',110),('other_charts',125),('other249',205)):
        j.call('build-'+name,75,j.env.get('CXX','c++'),'-O3','-std=c++20','-Wall','-Wextra','-pedantic',
               root/'alternate'/(name+'.cpp'),'-o',j.bin/name)
        j.native(name,limit,d,output=d/(name+'.txt'))
        print((d/(name+'.txt')).read_text(),end='',flush=True)
    count=verify(d,root/'certificates/roots.sha256')
    print('PASS square, chart, seed boundary and early deletion checks,',count,'files.')

def primary(j):
    d=j.out
    c=d/'core';answers=d/'end'
    for x in (c,d/'blocks',answers):x.mkdir()
    initial(j,programs)
    o=d/'original.tsv';above=d/'above.tsv';planes=d/'planes.tsv'
    j.native('broad',300,d/'skip14.tsv',c/'broad-witness.tsv',output=c/'broad.tsv')
    j.native('broaden',90,o,above,c)
    j.native('axis',100,o,planes,d/'seed16.tsv',d)
    j.native('axis_orbits',80,d/'axis3.tsv',d/'axis-transport.tsv',d/'axis-orbits.tsv')
    j.native('project478',350,o,planes,d/'seed16.tsv',d/'pure.tsv')
    def groups(base,i,prefix):
        j.native('group17',480,o,above,i,base/f'{prefix}a{i}.tsv',base/f'{prefix}g{i}.tsv',
                 label=f'{prefix}solve{i}',output=base/f'{prefix}solve{i}.tsv')
    for i in ordinary:
        j.native('collisions',135,o,above,i,0,label='census'+str(i),output=d/f'a{i}.tsv')
        groups(d,i,'')
    for i,k in special.items():
        j.native('collisions',135,o,above,i,k,label='extra'+str(i),output=d/f'sa{i}.tsv')
        groups(d,i,'s')
    for i in core:groups(c,i,'')
    j.native('three',90,o,d,d/'three.tsv')
    for i in core:j.native('three',320,o,c,c/f'h{i}.tsv',f'g{i}',label=f'three{i}')
    j.native('front19',210,o,d,d/'five.tsv')
    j.native('front19',380,o,d,d/'core.tsv','core',label='front-core')
    j.native('union19',190,o,d)
    j.py('triangle_audit',90,d)
    split(d)
    for k,n,label in blocks():
        base=d/'blocks'/label
        j.native('group19',450,o,planes,k,base/'front.tsv',base/'n.tsv',label=f'{label}-group',
                 output=base/'report.tsv')
        with (base/'report.tsv').open() as inp:assert sum(1 for _ in inp)==n
        j.native('final19',530,o,base,k,base/'n.tsv',base/'w.tsv',base/'two.tsv',label=f'{label}-final')
    j.py('ledger',240,d)
    j.py('singles',230,d,answers)
    finish(j,answers)
    test=j.path/'faults'
    j.py('controls',30,d,test)
    j.compile('controls')
    j.native('controls',75,test/'fixtures.tsv',label='oracles')
    count=verify(d,root/'certificates/finite.sha256')
    print('PASS primary computation,',count,'result files including the full traversal ledger')
def finish(j,answers):
    j.py('match',75,answers/'roster.json',answers)
    j.py('force',70,answers)
    j.py('witness',30,answers/'integer.json')
    j.py('lean_data',20,answers/'roster.json',root/'certificates/long-rows.json',answers/'Roster.lean')
    assert (answers/'Roster.lean').read_bytes()==(root/'formal/Roster.lean').read_bytes()
    for f in (root/'certificates').iterdir():
        if (answers/f.name).is_file():assert digest(answers/f.name)==digest(f),f
    (j.path/'out.sha256').write_text(encode(inventory(j.out)))

def compare(j,d):
    from completion import validate
    validate(d.parent)
    j.compile('opposite')
    def run(k,label,source,answers,ledger):
        report=j.out/f'{label}.tsv'
        j.native('opposite',570,d/'original.tsv',k,source,answers,label='other-'+label,output=report)
        with ledger.open() as primary,report.open()as other:
            total=[0]*7
            for idx,(p,q) in enumerate(zip(primary,other,strict=True)):
                key,line,pin,n,l,s=map(int,p.split())
                row=list(map(int,q.split()))
                assert len(row)==7 and key==row[0]==k and line==idx==row[1] and s==row[5]
                assert row[2]>=row[3]>=row[4]>=row[6]>=0 and s>=row[6]
                assert bool(row[4])==bool(row[5])==bool(row[6])
                for i,x in enumerate(row[2:]):total[2+i]+=x
                total[0]+=1;total[1]+=n
        assert total[0]>0
        return total
    records={}
    for i in (*ordinary,*core):
        folder=d if i in ordinary else d/'core'
        for p in (('','s') if i in special else ('',)):
            name=f'{p}a{i}'
            records[name]=run(i,name,folder/f'{name}.tsv',folder/f'{p}g{i}.tsv',folder/f'{p}solve{i}.tsv')
    for k,n,name in blocks():
        folder=d/'blocks'/name
        records[name]=run(k,name,folder/'front.tsv',folder/'n.tsv',folder/'report.tsv')
        assert records[name][0]==n
    assert len(records)==32
    with (j.out/'totals.tsv').open('x')as f:
        for key,values in sorted(records.items()):print(key,*values,file=f)
    validate(d.parent)
    count=verify(j.out,root/'certificates/opposite.sha256')
    (j.path/'out.sha256').write_text(encode(inventory(j.out)))
    print('PASS second solver',count,'result files. Across all sources:',list(map(sum,zip(*records.values()))))

def bits(j,d):
    """Reconstruct the missing output bits by disjoint right-kernel probes."""
    from completion import validate
    validate(d.parent)
    extra=j.path/'every-single';extra.mkdir()
    j.compile('second_bits')
    summary={}
    examples=[]
    def run(k,name):
        label='solve-'+name
        report=j.out/(name+'.tsv')
        full=[extra/(name+'.tsv')] if k>=478 else []
        j.native('second_bits',530,d,k,name,*full,label=label,output=report)
        v=list(map(int,report.read_text().split()))
        assert len(v)==18 and v[0]==k and min(v)>=0 and v[1]>=v[2]
        assert v[4]==(7 if k<478 else 3)*v[3]+v[8]
        assert name not in summary
        summary[name]=v
        lows=(j.logs/(label+'.err')).read_text().splitlines()
        assert len(lows)==v[5]+v[6]
        examples.extend(lows)
    for k in (*ordinary,*core):
        run(k,'g'+str(k))
        if k in special:run(k,'sg'+str(k))
    for k,n,name in blocks():
        run(k,name)
    assert len(summary)==32
    with (j.out/'counts.tsv').open('x')as f:
        for name,row in sorted(summary.items()):print(name,*row,file=f)
    with (j.out/'low.tsv').open('x')as f:
        for s in examples:print(s,file=f)
    j.py('low',35,j.out/'low.tsv')
    print((j.logs/'low.out').read_text())
    for is_plane in (True,False):
        group=[v for k,v in summary.items() if ('.' in k)==is_plane]
        print('Totals','plane' if is_plane else 'three-space',list(map(sum,zip(*group)))[1:])
    validate(d.parent)
    j.py('single_end',240,d,extra)
    print((j.logs/'single_end.out').read_text())
    assert len(inventory(extra))==22
    (j.path/'single.sha256').write_text(encode(inventory(extra)))
    count=verify(j.out,root/'certificates/bits.sha256')
    (j.path/'out.sha256').write_text(encode(inventory(j.out)))
    print('PASS opposite-side restoration,',count,'files.')
