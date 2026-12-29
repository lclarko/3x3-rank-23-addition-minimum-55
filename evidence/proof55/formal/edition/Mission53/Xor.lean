module
public import Mission53.Model
/-! XOR identities for the rectangular block test. Only Lean core is used. -/
@[expose] public section
namespace Mission53

open AddLB

theorem parity_false (n : Nat) : xsum (fun _ => false) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xsum, ih]

theorem parity_split (f g : Nat → Bool) (n : Nat) :
    xsum (fun i => f i ^^ g i) n = (xsum f n ^^ xsum g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xsum, ih]
    cases xsum f n <;> cases xsum g n <;> cases f n <;> cases g n <;> rfl

theorem parity_swap (m n : Nat) (f : Nat → Nat → Bool) :
    xsum (fun i => xsum (f i) n) m = xsum (fun j => xsum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [xsum, parity_false]
  | succ m ih =>
    rw [xsum, ih]
    simp only [xsum]
    rw [parity_split]

theorem left_parity (b : Bool) (f : Nat → Bool) (n : Nat) :
    (b && xsum f n) = xsum (fun j => b && f j) n := by
  cases b <;> simp [parity_false]

theorem right_parity (f : Nat → Bool) (n : Nat) (b : Bool) :
    (xsum f n && b) = xsum (fun j => f j && b) n := by
  cases b <;> simp [parity_false]

theorem parity_pick (n i : Nat) (f : Nat → Bool) :
    xsum (fun j => if j = i then f j else false) n =
      if i < n then f i else false := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    rw [xsum, ih]
    by_cases e : n = i
    · subst n; simp
    · have : i < n + 1 ↔ i < n := by omega
      simp [this, e]

theorem parity_at {n i : Nat} (hi : i < n) (f : Nat → Bool) :
    xsum (fun j => if j = i then f j else false) n = f i := by
  rw [parity_pick, ite_eq_left hi]

/-- Collect the coefficients of nine 3 by 3 blocks, in the original order. -/
def combine (B : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => combine B a n ^^^ (if a.testBit n then B n else 0)

theorem combine_bit (B : Nat → Nat) (a n s : Nat) :
    (combine B a n).testBit s =
      xsum (fun i => a.testBit i && (B i).testBit s) n := by
  induction n with
  | zero => simp [combine, xsum]
  | succ n ih =>
    rw [combine, Nat.testBit_xor, ih, xsum]
    cases a.testBit n <;> simp

theorem bit_pack {i n : Nat} (hi : i < n) (f : Nat → Bool) :
    (bsum f n).testBit i = f i := by simp [testBit_bsum, hi]

theorem bit_bound_ext {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (he : ∀ i, i < n → x.testBit i = y.testBit i) : x = y := by
  exact (bsum_testBit hx).symm.trans ((bsum_congr he).trans (bsum_testBit hy))

theorem parity_nine (f : Nat → Bool) :
    xsum f 9 = xsum (fun j => xsum (fun t => f (3*j+t)) 3) 3 := by
  simp only [xsum, Bool.false_xor, Bool.xor_assoc]
  <;> rfl

end Mission53
