module
public import Mission53.Cards
public import Mission53.Inverse
/-!
Packed evidence. A row uses 23 label masks, 9 blocks and 9 inverse rows,
in consecutive fields of 9 bits starting at bit zero. The short path to
the image cardinalities and the block transpose is justified by theorems.
-/
@[expose] public section
namespace Mission53
open AddLB

def field9 (z i : Nat) := (z >>> (9*i)) % 512

def block9 (z i : Nat) := field9 z (23+i)

def inverse9 (z i : Nat) := field9 z (32+i)

def resolve (z : Nat) (s : Fin 23) : Nat := field9 z s.val

def shortRow (B : Nat → Nat) (p : Nat) : Nat :=
  let k := 3*(p/3)
  let t := 3*(p%3)
  ((B k >>> t) % 8) ||| (((B (k+1) >>> t) % 8) <<< 3) ||| (((B (k+2) >>> t) % 8) <<< 6)

theorem shortRow_exact (B : Nat → Nat) (p : Nat) : shortRow B p = asRow B p := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold shortRow asRow
  simp only [show 8 = 2^3 by rfl,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,testBit_bsum]
  by_cases h : j < 9
  · have one : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · have a : ¬ j-6 < 3 := by omega
    have b : ¬ j-3 < 3 := by omega
    have c : ¬ j < 3 := by omega
    simp [h,a,b,c]

theorem weightSmall (z x n : Nat) : combine (block9 z) x n < 2^9 := by
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    rw [combine]
    apply Nat.xor_lt_two_pow ih
    split
    · exact Nat.mod_lt _ (by decide)
    · decide

def packedBound (z : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => packedBound z n * card (combine (block9 z) (field9 z n) 9)

theorem bound_exact (z n : Nat) :
    packedBound z n = loadBound (block9 z) (field9 z) n := by
  unfold loadBound
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packedBound, ih, imageProduct, cards_exact _ (weightSmall _ _ _)]

def fastOK (z : Nat) : Bool :=
  ((List.range 9).all (fun j => combine (shortRow (block9 z)) (inverse9 z j) 9 == 2^j)) &&
    decide (packedBound z 23 < 2^27)

theorem fast_strict {z : Nat} (ok : fastOK z = true) : Strict (resolve z) := by
  have he : shortRow (block9 z) = asRow (block9 z) := funext (shortRow_exact _)
  simp only [fastOK, Bool.and_eq_true, he, decide_eq_true_eq] at ok
  refine ⟨block9 z, inv_full (G:=inverse9 z) ok.1, ?_⟩
  rw [bound_eq (block9 z) (v:=field9 z), ← bound_exact]
  · exact ok.2
  · intro i hi
    rw [ofFin_lt _ hi]
    rfl

end Mission53
#print axioms Mission53.fast_strict
