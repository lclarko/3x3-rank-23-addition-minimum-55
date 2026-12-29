module
public import Mission53.Proper
public import Mission53.TableInput
/-! Moving cited, single-space statements to any binary row/column frame. -/
@[expose] public section
namespace Mission53.RR.Reduction
open AddLB
open PointProof (frame matrix frame_inverse)

def row (i : Nat) := rows.getD i ⟨0,[],0,0⟩
def space (i : Nat) := spanWords (row i).basis
def Claim (i : Nat) := Fact (space i) (row i).lower

structure Move where
  source : Nat
  left : Nat
  right : Nat
  transpose : Bool

def Move.check (e : Move) (i : Nat) : Bool :=
  decide (e.source < i ∧ e.left < 168 ∧ e.right < 168)

def op (b : Bool) (x : Nat) := if b then reflect x else x

def turn (e : Move) (x : Nat) : Nat :=
  rowChange (matrix (frame e.left).1)
    (reflect (rowChange (matrix (frame e.right).1) (reflect (op e.transpose x))))

def undo (e : Move) (x : Nat) : Nat :=
  op e.transpose (reflect (rowChange (matrix (frame e.right).2)
    (reflect (rowChange (matrix (frame e.left).2) x))))

theorem undo_turn (e : Move) (a : e.left < 168) (b : e.right < 168)
    {x : Nat} (hx : x < 512) : undo e (turn e x) = x := by
  have l := (frame_inverse _ a).2
  have r := (frame_inverse _ b).2
  have tr (z : Nat) : reflect z < 512 := bsum_lt _ 9
  have row (P : Mat) (z : Nat) : rowChange P z < 512 := bsum_lt _ 9
  have small : op e.transpose x < 512 := by
    unfold op;split
    · exact tr _
    · exact hx
  unfold undo turn
  rw [rowChange_cancel _ _ l (tr _),reflect_cancel (row _ _),
    rowChange_cancel _ _ r (tr _),reflect_cancel small]
  unfold op
  cases e.transpose <;> simp [reflect_cancel hx]

theorem inverse_frame {n : Nat} (e : Move) (a : e.left < 168) (b : e.right < 168)
    (u : Fin n → Nat) : Reframe u (fun i => undo e (u i)) := by
  obtain ⟨l,l'⟩ := frame_inverse _ a
  obtain ⟨r,r'⟩ := frame_inverse _ b
  have f := Reframe.trans (Reframe.step u _ _ l' l)
    (Reframe.trans (Reframe.transpose _)
      (Reframe.trans (Reframe.step _ _ _ r' r) (Reframe.transpose _)))
  unfold undo op
  cases e.transpose with
  | false => exact f
  | true => exact Reframe.trans f (Reframe.transpose _)

theorem inside (j : Nat) (hj : j < 496) : row j ∈ rows := by
  have h : j < rows.length := by rw [size];exact hj
  simp only [row,List.getD,List.getElem?_eq_getElem h,Option.getD]
  exact List.getElem_mem h

theorem low (j : Nat) (hj : j < 496) : ∀ x ∈ space j, x < 512 := by
  have hs := List.all_eq_true.mp fields (row j) (inside j hj)
  let B := (row j).basis
  have small : ∀ x ∈ B, x < 512 := fun x hx => of_decide_eq_true (List.all_eq_true.mp hs x hx)
  intro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  have sub (d : Nat) (h : d ≤ B.length) : combine (fun z => B.getD z 0) k d < 2^9 := by
    induction d with
    | zero => simp [combine]
    | succ d ih =>
      rw [combine]
      apply Nat.xor_lt_two_pow (ih (by omega))
      split
      · have e : d < B.length := by omega
        simp only [List.getD,List.getElem?_eq_getElem e,Option.getD]
        exact small _ (List.getElem_mem e)
      · decide
  exact sub B.length (Nat.le_refl _)

theorem turn_xor (e : Move) (x y : Nat) :
    turn e (x ^^^ y) = turn e x ^^^ turn e y := by
  have r (P : Mat) (a b : Nat) :
      rowChange P (a ^^^ b) = rowChange P a ^^^ rowChange P b := by
    apply bit_bound_ext (n:=9) (bsum_lt _ 9)
      (Nat.xor_lt_two_pow (bsum_lt _ 9) (bsum_lt _ 9))
    intro t ht
    simp only [Nat.testBit_xor,bit_pack ht]
    rw [← parity_split]
    apply xsum_congr
    intro k _
    cases P (t/3) k <;> simp
  have t (a b : Nat) : reflect (a ^^^ b) = reflect a ^^^ reflect b := by
    apply bit_bound_ext (n:=9) (bsum_lt _ 9)
      (Nat.xor_lt_two_pow (bsum_lt _ 9) (bsum_lt _ 9))
    intro j hj
    simp [Nat.testBit_xor,bit_pack hj]
  unfold turn op
  cases e.transpose <;> simp [r,t]

theorem turn_zero (e : Move) : turn e 0 = 0 := by
  simp [turn,op,reflect_zero,rowChange_zero]

/-- The Boolean checker changes the basis first, then enumerates its span.
This avoids multiplying the frame matrices on every point. -/
def moved (e : Move) : List Nat := spanWords ((row e.source).basis.map (turn e))

theorem moved_mem (e : Move) {z : Nat} (hz : z ∈ moved e) :
    ∃ x ∈ space e.source, turn e x = z := by
  let B := (row e.source).basis
  have inter (m d : Nat) (hd : d ≤ B.length) :
      turn e (combine (fun j => B.getD j 0) m d) =
        combine (fun j => (B.map (turn e)).getD j 0) m d := by
    induction d with
    | zero => exact turn_zero e
    | succ d ih =>
      rw [combine,combine,turn_xor,ih (by omega)]
      have h : d < B.length := by omega
      have g : d < (B.map (turn e)).length := by simpa using h
      split
      · simp only [List.getD,List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,
          Option.getD,List.getElem_map]
      · rw [turn_zero]
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp hz
  have v : m ∈ List.range (2^B.length) := by simpa [B] using h
  refine ⟨combine (fun j => B.getD j 0) m B.length,List.mem_map.mpr ⟨m,v,rfl⟩,?_⟩
  simpa only [List.length_map] using inter m B.length (Nat.le_refl _)

theorem transport (e : Move) (src : e.source < 496) (a : e.left < 168) (b : e.right < 168)
    (h : Claim e.source) : Fact (moved e) (row e.source).lower := by
  intro n u v w hd
  obtain ⟨v',w',hd'⟩ := (inverse_frame e a b u).realizable ⟨v,w,hd⟩
  apply Nat.le_trans (h _ _ _ _ hd')
  unfold outsideCount
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange n))
  intro i hi
  have hn : undo e (u i) ∉ space e.source := of_decide_eq_true (List.mem_filter.mp hi).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
  intro hm
  obtain ⟨x,hx,t⟩ := moved_mem e hm
  apply hn
  rw [← t,undo_turn e a b (low e.source src x hx)]
  exact hx

end Mission53.RR.Reduction
#print axioms Mission53.RR.Reduction.transport
