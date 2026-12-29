module
public import Mission53.Strict
/-! A small checker for nine inverse rows and a list of slot masks. -/
@[expose] public section
namespace Mission53
open AddLB

def asRow (B : Nat → Nat) (p : Nat) : Nat :=
  bsum (fun q => (B (3*(p/3) + q/3)).testBit (3*(p%3)+q%3)) 9

def pair9 (v x : Nat) : Bool :=
  xsum (fun q => v.testBit q && x.testBit q) 9

theorem pair_asRow (B : Nat → Nat) (p x : Nat) :
    pair9 (asRow B p) x = blockAt B x (p/3) (p%3) := by
  unfold pair9 blockAt
  rw [parity_nine]
  refine xsum_congr (fun j hj => xsum_congr (fun t ht => ?_))
  have ha : (3*j+t)/3 = j := by omega
  have hb : (3*j+t)%3 = t := by omega
  have hd : 3*j+t<9 := by omega
  unfold asRow
  rw [bit_pack hd, ha, hb]

theorem pair_linear (rows : Nat → Nat) (a x : Nat) :
    pair9 (combine rows a 9) x =
    xsum (fun p => a.testBit p && pair9 (rows p) x) 9 := by
  unfold pair9
  simp only [combine_bit, right_parity, left_parity, Bool.and_assoc]
  rw [parity_swap]

theorem pair_unit {p : Nat} (hp : p < 9) (x : Nat) :
    pair9 (2^p) x = x.testBit p := by
  unfold pair9
  rw [← parity_at hp (fun q => x.testBit q)]
  apply xsum_congr
  intro q _
  rw [Nat.testBit_two_pow]
  by_cases e : p = q <;> simp [e,Ne.symm]

def invOK (B G : Nat → Nat) : Bool :=
  (List.range 9).all (fun j => combine (asRow B) (G j) 9 == 2^j)

theorem inv_full {B G : Nat → Nat} (h : invOK B G = true) : Full B := by
  simp only [invOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro x hx y hy he
  apply bit_bound_ext (n:=9) hx hy
  intro p hp
  rw [← pair_unit hp x, ← pair_unit hp y, ← h p hp, pair_linear, pair_linear]
  apply xsum_congr
  intro q hq
  rw [pair_asRow, pair_asRow, he _ (by omega) _ (by omega)]

/-- Exact proof data, with no use of the code that discovered the weights. -/
structure Record where
  labels : List Nat
  blocks : List Nat
  inverse : List Nat

def vec (l : List Nat) (i : Nat) : Nat := l.getD i 0

def Record.ok (r : Record) : Bool :=
  r.labels.length == 23 && r.blocks.length == 9 && r.inverse.length == 9 &&
  invOK (vec r.blocks) (vec r.inverse) &&
  decide (loadBound (vec r.blocks) (vec r.labels) 23 < 2^27)

theorem bound_eq {u v : Nat → Nat} (B : Nat → Nat) {n : Nat}
    (h : ∀ i, i < n → u i = v i) : loadBound B u n = loadBound B v n := by
  unfold loadBound
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [imageProduct, ih (fun i hi => h i (by omega)), h n (by omega)]

def Record.leg (r : Record) (t : Fin 23) := vec r.labels t.val

theorem Record.strict {r : Record} (h : r.ok = true) : Strict r.leg := by
  simp only [Record.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨vec r.blocks, inv_full h.1.2, ?_⟩
  rw [bound_eq (vec r.blocks) (v := vec r.labels)]
  · exact h.2
  · intro i hi
    rw [ofFin_lt _ hi]
    rfl

end Mission53
#print axioms Mission53.Record.strict
