module
public import Mission53.Packed
/-! Unrolled nine-column action. This changes only certificate checking. -/
@[expose] public section
namespace Mission53

def takeBit (x i b : Nat) := ((x >>> i) % 2) * b

theorem takeBit_eq (x i b : Nat) : takeBit x i b = if x.testBit i then b else 0 := by
  have h : x.testBit i = decide ((x >>> i)%2 = 1) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.testBit_eq_decide_div_mod_eq
  rw [h,takeBit]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with e|e <;> simp [e]

def sum9 (B : Nat → Nat) (x : Nat) : Nat :=
  takeBit x 0 (B 0) ^^^ takeBit x 1 (B 1) ^^^ takeBit x 2 (B 2) ^^^
  takeBit x 3 (B 3) ^^^ takeBit x 4 (B 4) ^^^ takeBit x 5 (B 5) ^^^
  takeBit x 6 (B 6) ^^^ takeBit x 7 (B 7) ^^^ takeBit x 8 (B 8)

theorem sum9_eq (B : Nat → Nat) (x : Nat) : sum9 B x = combine B x 9 := by
  simp only [sum9, takeBit_eq, combine, Nat.zero_xor]
  <;> rfl

def fastBound (z : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => fastBound z n * card (sum9 (block9 z) (field9 z n))

theorem fastBound_eq (z n : Nat) : fastBound z n = packedBound z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastBound,ih,packedBound,sum9_eq]

def valid (z : Nat) : Bool :=
  ((List.range 9).all (fun j => sum9 (shortRow (block9 z)) (inverse9 z j) == 2^j)) &&
    decide (fastBound z 23 < 2^27)

theorem valid_strict {z : Nat} (ok : valid z = true) : Strict (resolve z) := by
  apply fast_strict
  simp only [valid, sum9_eq, fastBound_eq] at ok
  exact ok

end Mission53
#print axioms Mission53.valid_strict
