module
public import Mission53.Block
public import Mission53.Count
/-!
A full block operator is injective on three lanes, hence has 2^27 distinct
symbols to transmit through the product slots. Counting each small image
avoids a separate rank library. Over F2 its cardinality is 2^(small rank),
but this identification is unnecessary for the formal proof.
-/
@[expose] public section
namespace Mission53
open AddLB

def loadBound (B u : Nat → Nat) (n : Nat) : Nat :=
  imageProduct (fun t => smallImages (combine B (u t) 9)) n

theorem block_bound {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    {B : Nat → Nat} (hb : Full B) : 2^27 ≤ loadBound B (ofFin u) n := by
  exact bounded_maps _ (fun x t => symbol B (ofFin u t) (ofFin v t) x)
    (fun _ _ _ _ => symbol_mem _ _ _ _) (symbol_injection hd hb)

def Strict {n : Nat} (u : Fin n → Nat) : Prop :=
  ∃ B : Nat → Nat, Full B ∧ loadBound B (ofFin u) n < 2^27

theorem strict_excludes {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) :
    ¬ Strict u := by
  rintro ⟨B,hb,hs⟩
  exact Nat.not_lt_of_ge (block_bound hd hb) hs

end Mission53
#print axioms Mission53.block_bound
#print axioms Mission53.strict_excludes
