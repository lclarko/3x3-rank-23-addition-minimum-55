"""Regenerate the list interfaces using the alternative eliminations described in the article."""
from pathlib import Path
import sys
if not __debug__ or not sys.flags.isolated or not sys.flags.dont_write_bytecode:raise SystemExit('Use -B -IS')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from jobs import root,Jobs,verify,encode,inventory
from omit_test import omission
def run(j,d):
    from completion import validate
    validate(d.parent)
    a=root/'alternate'
    for name in ('reindex','second_square','other_charts','other249','branches','tree_end',
                 'other_lifts','other_five','other_front','helper_truth'):
        j.call('build-'+name,75,j.env.get('CXX','c++'),'-O3','-std=c++20','-Wall','-Wextra','-pedantic',
               a/(name+'.cpp'),'-o',j.bin/name)
    def report(name,limit,*extra,tag=None):
        tag=tag or name
        file=j.out/(tag+'.txt')
        j.native(name,limit,d,*extra,output=file,label=tag)
        print(file.read_text(),end='',flush=True)
    report('reindex',125)
    report('second_square',110)
    report('other_charts',125)
    report('other249',205)
    directory=j.out/'unrestricted';directory.mkdir()
    for start,end in ((0,1),(1,4),(4,5),(5,8),(8,9),(9,30),(30,58)):
        tag=str(start)
        j.native('branches',480,d/'skip14.tsv',start,end,directory/(tag+'-seeds.tsv'),
                 label='tree-'+tag,output=directory/(tag+'.tsv'))
    report('tree_end',125,directory)
    report('other_lifts',320,directory,j.out/'axis-four.tsv')
    for k in (414,416,427,428,432):report('other_five',160,k,tag='five-'+str(k))
    report('other_front',230)
    directory=j.out/'prices';directory.mkdir()
    def price(name):
        p=j.call('pricing-'+name,75,sys.executable,'-B','-IS',a/'price_end.py',d,directory,name)
        print(p.read_text(),end='',flush=True)
    price('start')
    j.native('helper_truth',180,directory/'literal.tsv',output=directory/'helpers.tsv')
    price('finish')
    omission(j,d)
    validate(d.parent)
    (j.path/'out.sha256').write_text(encode(inventory(j.out)))
    n=verify(j.out,root/'certificates/coverage.sha256')
    print('PASS alternate coverage and controls.',n,'files.')
if __name__=='__main__':run(Jobs(Path(sys.argv[2])),Path(sys.argv[1]).resolve())
