module
public import Mission53.Domain
/-! The mask/count statement, restricted to the actual representative spaces. -/
@[expose] public section
namespace Mission53
open AddLB

def outsideCount {n : Nat} (S : List Nat) (u : Fin n → Nat) : Nat :=
  ((List.finRange n).filter (fun i => decide (u i ∉ S))).length

/-- The all-length statement used from the numerical literature. The three
legs are nine-bit codes in AddLB's cyclic convention. -/
def Fact (S : List Nat) (r : Nat) : Prop :=
  ∀ (n : Nat) (u v w : Fin n → Nat), IsDecomp u v w → r ≤ outsideCount S u

end Mission53
