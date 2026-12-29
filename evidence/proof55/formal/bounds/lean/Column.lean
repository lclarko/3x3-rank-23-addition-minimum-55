import Execute
namespace Cited
set_option maxHeartbeats 400000
set_option maxRecDepth 32768
variable {A B : Bit} {P Q : Code}

structure Inputs (A B : Bit) (P : Code) : Prop where
  size : 18 < P.length
  zero : val A B P zero_step = false
  left : ∀ i j, val A B P (a_read i j) = A i j
  right : ∀ i j, val A B P (b_read i j) = B i j

theorem opening_code : opening_steps = [.fromA 0 0, .fromA 0 1, .fromA 0 2, .fromA 1 0, .fromA 1 1, .fromA 1 2, .fromA 2 0, .fromA 2 1, .fromA 2 2, .fromB 0 0, .fromB 0 1, .fromB 0 2, .fromB 1 0, .fromB 1 1, .fromB 1 2, .fromB 2 0, .fromB 2 1, .fromB 2 2, .sub 0 0] := by rfl

theorem opening_values (A B : Bit) : run opening_steps A B = [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2, B 0 0, B 0 1, B 0 2, B 1 0, B 1 1, B 1 2, B 2 0, B 2 1, B 2 2, false] := by
  rw [opening_code]
  simp [run,step_value]

theorem opened (A B : Bit) : Inputs A B opening_steps := by
  have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  refine ⟨by rw [opening_code];decide,?_,?_,?_⟩
  · rw [val,opening_values];rfl
  · intro i j
    rw [val,opening_values]
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl
  · intro i j
    rw [val,opening_values]
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl

theorem Inputs.extend (e : Inputs A B P) (g : Grows A B P Q) : Inputs A B Q := by
  have n := e.size
  exact ⟨Nat.lt_of_lt_of_le n g.len,(g.old _ n).trans e.zero,
    fun i j => (g.old (a_read i j) (by unfold a_read;omega)).trans (e.left i j),
    fun i j => (g.old (b_read i j) (by unfold b_read;omega)).trans (e.right i j)⟩

def lin (M : Wt) (X : Bit) := all_cells.foldr (fun p b =>
  (reduceInt (M p.1 p.2) && X p.1 p.2) ^^ b) false

attribute [local irreducible] emit_weighted_sum

theorem compute (e : Inputs A B P) (M : Wt) (loc : Pos → Pos → Nat) (X : Bit)
    (range : ∀ i j, loc i j < 18) (eq : ∀ i j, val A B P (loc i j) = X i j) :
    let R := emit_weighted_sum P (weights_against M loc) zero_step
    Grows A B P R.1 ∧ R.2 < R.1.length ∧ val A B R.1 R.2 = lin M X := by
  let pair (p : Pos × Pos) := (M p.1 p.2,loc p.1 p.2)
  have mapped : weights_against M loc = all_cells.map pair := by
    simp [weights_against,all_cells,pair,List.map_flatMap,Function.comp_def]
  have good (x) (hx : x ∈ weights_against M loc) : Prod.snd x < P.length := by
    rw [mapped] at hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_trans (range _ _) e.size
  have count (C : List (Pos × Pos)) :
      total A B P (C.map pair) =
        C.foldr (fun p b => (reduceInt (M p.1 p.2) && X p.1 p.2) ^^ b) false := by
    induction C with
    | nil => rfl
    | cons p t ih =>
      simp only [total,List.map_cons,List.foldr_cons,pair,eq] at ih ⊢
      rw [ih]
  have q := accumulated A B P (weights_against M loc) zero_step e.size good
  refine ⟨q.1,q.2.1,q.2.2.trans ?_⟩
  rw [e.zero,Bool.false_xor,mapped]
  exact count _

theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {x y : α} {p q : β}
    (ex : x = y) (ep : p = q) : f x p = f y q := by cases ex;cases ep;rfl

theorem product (e : Inputs A B P) (m n : Wt) :
    let R := emit_column P m n
    Grows A B P R.1 ∧ R.2 < R.1.length ∧
      val A B R.1 R.2 = (lin m A && lin n B) := by
  rw [emit_column]
  have a := compute e m a_read A (by intro i j;unfold a_read;omega) e.left
  generalize h : emit_weighted_sum P (weights_against m a_read) zero_step = first at a ⊢
  obtain ⟨P1,r1⟩ := first
  dsimp only at a ⊢
  have later := e.extend a.1
  have b := compute later n b_read B (by intro i j;unfold b_read;omega) later.right
  generalize g : emit_weighted_sum P1 (weights_against n b_read) zero_step = second at b ⊢
  obtain ⟨P2,r2⟩ := second
  dsimp only at b ⊢
  let s := Step.mul r1 r2
  refine ⟨(a.1.trans b.1).trans (arith A B P2 s (by intros; rfl)),
    show P2.length < (P2 ++ [s]).length by simp,?_⟩
  change val A B (P2 ++ [s]) P2.length = _
  rw [new_val]
  change (val A B P2 r1 && val A B P2 r2) = _
  exact congrArg₂ and ((b.1.old _ a.2.1).trans a.2.2) b.2.2
end Cited
#print axioms Cited.product
