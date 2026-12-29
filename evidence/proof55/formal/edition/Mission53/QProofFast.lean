module
public import Mission53.QQuick
/-! Check identical scalar obligations using a proved block product. -/
@[expose] public section
namespace Mission53.RR.Q321.Quick
open AddLB Four
variable (op : Nat → Nat → Nat)

def validProbe (T : Probe) : Bool :=
  decide (T.h ≤ 9) &&
    (List.range (2^T.h)).all (fun a => op T.decode (op T.q (op T.embed a)) == a) &&
    (List.range 512).all (fun b => op T.q (op T.back (op T.q b)) == op T.q b)

def validTest (t : Test) (x : Nat) (L : List Nat) : Bool :=
  validProbe op t.probe && decide (t.probe.q < 512) &&
    [1,10,160,306].all (fun y => dot t.probe.q y == false) && dot t.probe.q x &&
    (((L.filter (dot t.probe.q)).length == t.probe.h) ||
      ((L.filter (dot t.probe.q)).length == t.probe.h+1)) &&
    t.kernels.all (fun k => decide (k < 512) && (op t.probe.q k == 0))

def imageBool (T : Probe) (Z : Nat) : Bool := op T.q (op T.back Z) == Z

def entries (t : Test) (L : List Nat) (Z : Nat) : List Nat :=
  if (L.filter (dot t.probe.q)).length == t.probe.h then
    (op t.probe.back Z ^^^ 512) :: t.kernels
  else if imageBool op t.probe Z then [] else t.kernels

def tags (c : ScalarCase) (Z : Nat) : List Nat := c.tests.flatMap (fun t => entries op t c.words Z)
def images (c : ScalarCase) (Z : Nat) : Bool :=
  c.tests.all (fun t => if (c.words.filter (dot t.probe.q)).length == t.probe.h then imageBool op t.probe Z else true)
def accept (c : ScalarCase) : Bool :=
  c.words.contains c.marked && c.tests.all (fun t => validTest op t c.marked c.words) &&
    (List.range 512).all (fun Z => !(images op c Z) ||
      (combine (fun i => (tags op c Z).getD i 0) (c.coeff.getD Z 0) (tags op c Z).length == 512))

theorem accurate (c : ScalarCase) : accept product c = c.good := by
  have eq : product = mul := funext (fun a => funext (exact_product a))
  rw [eq]
  rfl

end Mission53.RR.Q321.Quick
#print axioms Mission53.RR.Q321.Quick.accurate
