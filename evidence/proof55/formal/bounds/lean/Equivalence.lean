import Cells
/- The equivalence is for every condition list, every natural bound, all
   lengths (including zero), and every integer coefficient in the source. -/
namespace Cited
open Mission53 Mission53.RR AddLB
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] emit_weighted_sum emit_column emit_columns decomposition_to_program
variable {n : Nat} {u v w : Fin n → Nat} {L : Decomposition}

def allLabels (u v w : Fin n → Nat) :=
  (List.finRange n).map (fun t => (u t, v t, w t))

theorem parity_map {α β : Type} (l : List α) (f : α → β) (g : β → Bool) :
    tableParity (l.map f) g = tableParity l (fun t => g (f t)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [tableParity,List.foldr_cons,List.map_cons] at ih ⊢
    rw [ih]

theorem emitted (matchCol : L.map labels = allLabels u v w)
    (x y : Nat) (i k : Pos) :
    program_output (decomposition_to_program L) (mask_matrix x) (mask_matrix y) i k =
      tableOutput u v w x y i.val k.val := by
  rw [output]
  have eq : joined (mask_matrix x) (mask_matrix y) L i k =
      tableParity (L.map labels) (scalar x y i.val k.val) := by
    clear matchCol
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [tableParity,joined,List.map_cons,List.foldr_cons] at ih ⊢
      rw [direct,ih]
  rw [eq,matchCol,allLabels,parity_map]
  rfl

theorem valid_iff (S : List Nat) (h : L.map labels = allLabels u v w) :
    IsValidTableDecomposition (S.map mask_matrix) L ↔
      ∀ x, x < 512 → ∀ y, y < 512 → (∀ a ∈ S, dot x a = false) →
        ∀ i, i < 3 → ∀ k, k < 3 → tableOutput u v w x y i k = tableProduct x y i k := by
  constructor
  · intro valid x _ y _ cond i hi k hk
    have eq := valid (mask_matrix x) (mask_matrix y) ((admissible S x).mpr cond)
    let a : Pos := ⟨i,hi⟩
    let b : Pos := ⟨k,hk⟩
    have cmp := congrFun (congrFun eq a) b
    rw [emitted h,multiply] at cmp
    exact cmp
  · intro ok A B cond
    have matchA := decode A
    have matchB := decode B
    have good : ∀ a ∈ S, dot (code A) a = false :=
      (admissible S (code A)).mp (by rw [matchA];exact cond)
    have same := ok (code A) (small A) (code B) (small B) good
    funext i k
    have v0 := same i.val i.isLt k.val k.isLt
    rw [← emitted h (code A) (code B) i k,← multiply (code A) (code B) i k,matchA,matchB] at v0
    exact v0

theorem enumerate (D : Decomposition) :
    D.map labels = (List.finRange D.length).map (fun t => labels (D.get t)) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    simp

theorem equivalent (S : List Nat) (m : Nat) :
    SourceBound (S.map mask_matrix) m ↔ Mission53.RR.TableAtLeast S m := by
  constructor
  · intro bound n lt u v w fits ok
    let ds := allLabels u v w
    let D := ds.map triple
    have same : D.map labels = allLabels u v w := by
      rw [show D = (allLabels u v w).map triple from rfl,List.map_map,allLabels,List.map_map]
      apply List.map_congr_left
      intro i _
      exact from_labels _ (fits i).1 (fits i).2.1 (fits i).2.2
    have short : D.length = n := by simp [D,ds,allLabels]
    have need := bound D ((valid_iff S same).mpr ok)
    omega
  · intro lower D ok
    apply Nat.le_of_not_gt
    intro too
    let f := fun i => labels (D.get i)
    let u := fun i => (f i).1
    let v := fun i => (f i).2.1
    let w := fun i => (f i).2.2
    have set : D.map labels = allLabels u v w := enumerate D
    have low (t) : u t < 512 ∧ v t < 512 ∧ w t < 512 := ⟨small _,small _,small _⟩
    exact lower D.length (by omega) u v w low ((valid_iff S set).mp ok)
end Cited
#print axioms Cited.equivalent
