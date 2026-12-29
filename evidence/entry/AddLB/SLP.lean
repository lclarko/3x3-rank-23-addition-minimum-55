module
public import AddLB.Basic
/-! # AddLB.SLP: straight-line programs over F2 (XOR circuits)

An SLP over `n` unit inputs is a list of gates; every gate is the XOR of two earlier values. Gates are stored
NEWEST FIRST: in `(a, b) :: P` the head gate has index `n + P.length` and value `val a ^^^ val b`; indices `0..n-1`
are the inputs, with values the unit vectors `e_i = 2 ^ i`. The cost of a program is its number of gates
(`List.length`). A program computes a set `S` of vectors if every element of `S` is one of its values (inputs or
gates): units cost nothing and a vector needed twice is computed once.

The builder `xorIn` (XOR of two symbolic operands, `none` = the zero vector, emitting a gate only when both operands
are present) is used by the transposition construction and by the reduction mod 2. -/
@[expose] public section

namespace AddLB

/-- An F2 straight-line program, gates newest first (see the module doc). -/
abbrev SLP := List (Nat × Nat)

/-- value of index `v` in a program over `n` inputs (`0` for indices past the last gate) -/
def val (n : Nat) : SLP → Nat → Nat
  | [], v => if v < n then 2 ^ v else 0
  | (a, b) :: P, v => if v = n + P.length then val n P a ^^^ val n P b else val n P v

/-- well formed: every gate reads two earlier values (possibly the same one) -/
def WF (n : Nat) : SLP → Prop
  | [] => True
  | (a, b) :: P => a < n + P.length ∧ b < n + P.length ∧ WF n P

/-- `x` is a value (an input or a gate) of `P` -/
def IsVal (n : Nat) (P : SLP) (x : Nat) : Prop := ∃ v, v < n + P.length ∧ val n P v = x

/-- `P` computes the set `S` (a predicate on masks): `P` is well formed and every element of `S` is a value of `P` -/
def Computes (n : Nat) (P : SLP) (S : Nat → Prop) : Prop := WF n P ∧ ∀ x, S x → IsVal n P x

/-- `l(S) ≥ k` over `n` unit inputs: every SLP computing `S` has at least `k` gates -/
def LGe (n : Nat) (S : Nat → Prop) (k : Nat) : Prop := ∀ P : SLP, Computes n P S → k ≤ P.length

/-! ## Values -/

theorem val_cons_lt (n : Nat) (a b : Nat) (P : SLP) {v : Nat} (hv : v < n + P.length) :
    val n ((a, b) :: P) v = val n P v := by
  have : v ≠ n + P.length := Nat.ne_of_lt hv
  simp [val, this]

theorem val_head (n : Nat) (a b : Nat) (P : SLP) : val n ((a, b) :: P) (n + P.length) = val n P a ^^^ val n P b := by
  simp [val]

theorem val_input (n : Nat) : ∀ (P : SLP) {i : Nat}, i < n → val n P i = 2 ^ i
  | [], i, hi => by simp [val, hi]
  | (a, b) :: P, i, hi => by
    rw [val_cons_lt n a b P (by omega)]
    exact val_input n P hi

theorem isVal_input (n : Nat) (P : SLP) {i : Nat} (hi : i < n) : IsVal n P (2 ^ i) :=
  ⟨i, by omega, val_input n P hi⟩

/-! ## Extension of a program (old values kept) -/

/-- `Q'` extends `Q`: at least as long, and every old index keeps its value -/
def Ext (p : Nat) (Q Q' : SLP) : Prop := Q.length ≤ Q'.length ∧ ∀ w, w < p + Q.length → val p Q' w = val p Q w

theorem ext_refl (p : Nat) (Q : SLP) : Ext p Q Q := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ext_trans {p : Nat} {Q1 Q2 Q3 : SLP} (h12 : Ext p Q1 Q2) (h23 : Ext p Q2 Q3) : Ext p Q1 Q3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun w hw => by rw [h23.2 w (by have := h12.1; omega), h12.2 w hw]⟩

theorem ext_cons (p : Nat) (Q : SLP) (u v : Nat) : Ext p Q ((u, v) :: Q) :=
  ⟨Nat.le_succ _, fun _ hw => val_cons_lt p u v Q hw⟩

/-! ## Symbolic operands and the builder -/

/-- value of an operand: `none` is the zero vector -/
def ov (p : Nat) (Q : SLP) : Option Nat → Nat
  | none => 0
  | some v => val p Q v

/-- a valid operand: `none`, or an index of a value of `Q` -/
def Valid (p : Nat) (Q : SLP) : Option Nat → Prop
  | none => True
  | some v => v < p + Q.length

theorem valid_ext {p : Nat} {Q Q' : SLP} (h : Ext p Q Q') : ∀ {o : Option Nat}, Valid p Q o → Valid p Q' o
  | none, _ => True.intro
  | some _, hv => by have := h.1; simp only [Valid] at hv ⊢; omega

theorem ov_ext {p : Nat} {Q Q' : SLP} (h : Ext p Q Q') : ∀ {o : Option Nat}, Valid p Q o → ov p Q' o = ov p Q o
  | none, _ => rfl
  | some v, hv => h.2 v hv

/-- XOR of two operands; a gate is emitted only when both operands are present -/
def xorIn (p : Nat) (Q : SLP) : Option Nat → Option Nat → Option Nat × SLP
  | none, y => (y, Q)
  | some u, none => (some u, Q)
  | some u, some v => (some (p + Q.length), (u, v) :: Q)

theorem xorIn_ext (p : Nat) (Q : SLP) : ∀ x y, Ext p Q (xorIn p Q x y).2
  | none, _ => ext_refl p Q
  | some _, none => ext_refl p Q
  | some u, some v => ext_cons p Q u v

theorem xorIn_ov (p : Nat) (Q : SLP) : ∀ x y, Valid p Q x → Valid p Q y →
    ov p (xorIn p Q x y).2 (xorIn p Q x y).1 = ov p Q x ^^^ ov p Q y
  | none, y, _, _ => by simp [xorIn, ov]
  | some u, none, _, _ => by simp [xorIn, ov]
  | some u, some v, _, _ => by simp [xorIn, ov, val_head]

theorem xorIn_valid (p : Nat) (Q : SLP) : ∀ x y, Valid p Q x → Valid p Q y →
    Valid p (xorIn p Q x y).2 (xorIn p Q x y).1
  | none, _, _, hy => hy
  | some _, none, hx, _ => hx
  | some _, some _, _, _ => by simp [xorIn, Valid]

theorem xorIn_wf (p : Nat) (Q : SLP) (hQ : WF p Q) : ∀ x y, Valid p Q x → Valid p Q y → WF p (xorIn p Q x y).2
  | none, _, _, _ => hQ
  | some _, none, _, _ => hQ
  | some _, some _, hx, hy => ⟨hx, hy, hQ⟩

/-- the gate count of the builder: `|Q'| + [result present] = |Q| + [x present] + [y present]` -/
theorem xorIn_count (p : Nat) (Q : SLP) : ∀ x y,
    (xorIn p Q x y).2.length + ind (xorIn p Q x y).1 = Q.length + ind x + ind y
  | none, none => by simp [xorIn, ind]
  | none, some _ => by simp [xorIn, ind]
  | some _, none => by simp [xorIn, ind]
  | some _, some _ => by simp [xorIn, ind]

/-- an operand with nonzero value is present -/
theorem ov_ne_zero {p : Nat} {Q : SLP} {o : Option Nat} (h : ov p Q o ≠ 0) : ∃ v, o = some v := by
  cases o with
  | none => exact absurd rfl h
  | some v => exact ⟨v, rfl⟩

/-- a present valid operand names a value of the program -/
theorem isVal_of_ov {p : Nat} {Q : SLP} {v : Nat} (hv : Valid p Q (some v)) : IsVal p Q (ov p Q (some v)) :=
  ⟨v, hv, rfl⟩

end AddLB
