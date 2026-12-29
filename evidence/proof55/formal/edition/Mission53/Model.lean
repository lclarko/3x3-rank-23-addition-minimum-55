/- Adapted for this paper from T. S. Tomar, additions_lean, v1.0 (Apache-2.0).
   Changes include signed selection predicates for the integer programs of Zred.
   See proof/AddLB/LICENSE and RIGHTS.md. -/
module
public import AddLB.Zred
/-!
The input and output conventions are those of AddLB. Bit or entry 3*k+i
in the third leg is the multiplier for ordinary output C[i,k].
Both parent multipliers and all selectable output multipliers are signs.
ZWF, IsDecompZ, and exact gate counts are inherited from BilinAlgZ.
-/
@[expose] public section
namespace Mission53
open AddLB

def IsSign (c : Int) : Prop := c = 1 ∨ c = -1

def SignedGates : ZSLP → Prop
  | [] => True
  | (_, _, c, d) :: P => IsSign c ∧ IsSign d ∧ SignedGates P

def SignedVal (n : Nat) (P : ZSLP) (x : Nat → Int) : Prop :=
  ∃ v, v < n + P.length ∧ ∃ c : Int, IsSign c ∧ ∀ j, j < n → c * zval n P v j = x j

theorem SignedVal.zIsVal {n : Nat} {P : ZSLP} {x : Nat → Int}
    (h : SignedVal n P x) : ZIsVal n P x := by
  obtain ⟨v, hv, c, _, hc⟩ := h
  exact ⟨v, hv, c, hc⟩

/-- A staged integer program with free copying and negation, and paid binary sums or differences. -/
structure Signed (A : BilinAlgZ) : Prop where
  gatesA : SignedGates A.PA
  gatesB : SignedGates A.PB
  gatesC : SignedGates A.PC
  formsA : ∀ t, SignedVal 9 A.PA (A.u t)
  formsB : ∀ t, SignedVal 9 A.PB (A.v t)
  formsC : ∀ g, g < 9 → SignedVal 23 A.PC (rowDZ A.w g)

/-- A cost is attainable in the signed integer model. -/
def Attains (c : Nat) : Prop := ∃ A : BilinAlgZ, Signed A ∧ A.additions = c

def Optimal (c : Nat) : Prop := Attains c ∧ ∀ d, Attains d → c ≤ d

end Mission53
