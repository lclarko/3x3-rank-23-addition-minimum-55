module
public import Mission53.QBlocks
/-! Unroll the 9 by 9 inverse check using the proved fast row operation. -/
@[expose] public section
namespace Mission53.RR.Q321

def quick (L : List Nat) (z : Nat) : Bool :=
    (List.range 9).all (fun j => sum9 (shortRow (block9 z)) (inverse9 z j) == 2^j) &&
    pivot.all (fun x => sum9 (block9 z) x == 0) &&
    decide ((L.map (fun x => card (sum9 (block9 z) x))).prod < 2^27)

theorem quick_exact (L : List Nat) (z : Nat) : quick L z = pass L z := by
  have e : shortRow (block9 z) = asRow (block9 z) := funext (shortRow_exact _)
  simp only [quick,pass,invOK,sum9_eq,e]

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.quick_exact
