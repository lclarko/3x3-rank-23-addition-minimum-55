"""Translate generated certificates to data. The Lean checker validates the arithmetic."""
from pathlib import Path
import json,sys
assert __debug__ and sys.flags.dont_write_bytecode
roster,long_rows,out=map(Path,sys.argv[1:])
units={1<<i for i in range(9)}
def lit(it):return "["+",".join(map(str,it))+"]"
def barrier(wires,s):
    return units<=s and bool(wires-s) and not ({a^b for a in s for b in s}&(wires-s))
def cut(row):
    w=row['words']
    goal=set(w)|units
    d=sorted(goal-units)
    reach=set(units);x=y=[]
    if len(d)<13:
        while new:={a^b for a in reach for b in reach if a^b in goal}-reach:reach|=new
        assert barrier(goal,reach)
        if len(d)==11:
            x=goal-{448}
            y=goal-{438,502,503}
            assert barrier(goal,x) and barrier(goal,y)
            for a in reach:
                for b in reach:
                    h=a^b
                    assert h in d or any(not {z^h for z in q}&(goal-q) for q in (reach,x,y))
    else: reach=[]
    return "  ⟨"+",".join(lit(sorted(q)) for q in (w,d,reach,x,y))+"⟩"
a=json.loads(roster.read_bytes())
b=json.loads(long_rows.read_bytes())
assert len(a)==32 and len(b)==8
short=",\n".join(map(cut,a))
long=",\n".join("  ⟨"+lit(w)+","+lit(sorted(set(w)-units))+"⟩" for w in b)
out.write_text("""import WireBound

/-! Data from the one-leg and compatible-pair enumerations. -/
namespace Price55
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def shortRows : List Row := [
"""+short+"""
]

structure EndRow where
  words : List Nat
  demand : List Nat

def longRows : List EndRow := [
"""+long+"""
]

def audited (r : Row) : Bool :=
  correct r.words r.demand && costCheck r &&
    decide (r.words.length = 23) && decide (r.words.eraseDups.length ≤ 21) &&
    r.words.all (fun x => decide (r.words.count x ≤ 2))

def raw (r : EndRow) : Bool :=
  correct r.words r.demand && decide (16 ≤ r.demand.length)

theorem short_ok : shortRows.all audited = true := by decide +kernel
theorem long_ok : longRows.all raw = true := by decide +kernel

end Price55
#print axioms Price55.short_ok
#print axioms Price55.long_ok
""")
