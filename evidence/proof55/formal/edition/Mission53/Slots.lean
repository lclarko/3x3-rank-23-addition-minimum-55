module
public import Mission53.Strict
/-! The labels in a certificate can be sorted. Every occurrence still counts. -/
@[expose] public section
namespace Mission53
open AddLB

/-- The labels in slot order, retaining every multiplicity. -/
def words {n : Nat} (u : Fin n → Nat) : List Nat := (List.range n).map (ofFin u)

theorem prod_perm {l r : List Nat} (h : l.Perm r) : l.prod = r.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons, Nat.mul_left_comm y x]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem load_prod (B u : Nat → Nat) (n : Nat) :
    loadBound B u n =
    (((List.range n).map u).map (fun a => (smallImages (combine B a 9)).length)).prod := by
  unfold loadBound
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [imageProduct, ih, List.range_succ, List.map_append, List.map_append, List.prod_append]
    simp

theorem strict_permute {n : Nat} {u v : Fin n → Nat}
    (he : (words u).Perm (words v)) (h : Strict v) : Strict u := by
  obtain ⟨B,hf,hs⟩ := h
  refine ⟨B,hf,?_⟩
  rw [load_prod] at hs ⊢
  have hh := prod_perm (he.map (fun a => (smallImages (combine B a 9)).length))
  unfold words at hh
  rw [hh]
  exact hs

end Mission53
#print axioms Mission53.strict_permute
