"""Run from any directory under CPython -B -IS. All write modes require a fresh sibling or external path."""
from pathlib import Path
import argparse,sys,shutil,os
if not __debug__ or not sys.flags.isolated or not sys.flags.no_site or not sys.flags.dont_write_bytecode:
    raise SystemExit('Required flags: -B -IS, without -O')
sys.path.insert(0,str(Path(__file__).resolve().parent/'src'))
from jobs import Jobs,root,digest,inventory,encode,verify
import plan
from completion import validate
def intact():
    doc=root/'CHECKS.sha256'
    observed=inventory(root)
    observed.pop('CHECKS.sha256')
    assert encode(observed).encode('ascii')==doc.read_bytes(),'package inventory mismatch'
    return digest(doc)
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cmd=cli.add_subparsers(dest='task',required=True)
    cmd.add_parser('force',help='two rounds of local consistency on the 32 supplied rows')
    cmd.add_parser('quick',help='standard-library verification of the small certificates')
    for job in ['pairs','roots','finite','opposite','bits','coverage','formal','authority','recheck']:
        q=cmd.add_parser(job)
        q.add_argument('path',type=Path,help='new work directory, except recheck takes an existing finite run')
        if job in ('opposite','bits','coverage'):q.add_argument('--finite',type=Path,required=True,help='existing complete primary work directory')
        if job=='formal':q.add_argument('--lean-bin',type=Path,required=True,help='directory containing pinned lean and leanchecker')
        if job=='authority':q.add_argument('--archive',type=Path,required=True,help='original lb22_zenodo.zip')
    a=cli.parse_args()
    start=intact()
    if a.task=='quick':
        from quick import run
        run()
    elif a.task=='force':
        from force import verify as force_pairs
        force_pairs(root/'certificates')
    elif a.task=='recheck':
        n=validate(a.path)
        print('PASS retained finite file identities:',n)
    else:
        j=Jobs(a.path)
        if a.task=='pairs':
            cert=root/'certificates'
            shutil.copyfile(cert/'roster.json',j.out/'roster.json')
            plan.finish(j,j.out)
            names={'roster.json','Roster.lean','integer.json','matches.tsv','placement-counts.tsv'}
            expected={}
            for line in (cert/'finite.sha256').read_text().splitlines():
                h,p=line.split('  ',1)
                if p.startswith('end/') and p[4:] in names:
                    assert p[4:] not in expected
                    expected[p[4:]]=h
            assert expected.keys()==names and inventory(j.out)==expected
            print('PASS both matching methods from the supplied rows, the integer witness and exact Lean data.')
        elif a.task=='authority':
            j.py('authority',90,a.archive.resolve(),j.out/'restored')
            print((j.logs/'authority.out').read_text())
        elif a.task=='formal':
            from lean_check import run
            run(j,a.lean_bin)
        elif a.task=='roots':plan.foundation(j)
        elif a.task=='finite':plan.primary(j)
        elif a.task=='coverage':
            from cover_check import run
            run(j,a.finite.resolve()/'out')
        elif a.task=='bits':plan.bits(j,a.finite.resolve()/'out')
        elif a.task=='opposite':plan.compare(j,a.finite.resolve()/'out')
        else:raise ValueError(a.task)
    assert intact()==start
    if a.task=='finite':print('Completion recorded for',validate(j.path,issue=True),'files')
    print('Unchanged inventory',start)
if __name__=='__main__':main()
