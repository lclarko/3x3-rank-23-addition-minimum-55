module
public import Mission53.Facts
public import Mission53.Outside
/-! All-length mask facts imply the 23-slot projected inequalities. -/
@[expose] public section
namespace Mission53
open AddLB

def coefficient (u v w : Leg) (a b c : Nat) : Bool :=
  xsum (fun s => (ofFin u s).testBit a && (ofFin v s).testBit b && (ofFin w s).testBit c) 23

/-- For each of 81 pairs of opposite coordinates, the tensor discrepancy is a nine-bit vector. -/
def errorWord (u v w : Leg) (b c : Nat) :=
  bsum (fun a => tT a b c ^^ coefficient u v w a b c) 9

theorem residual_vanish {S : List Nat} {u v w : Leg} (proj : Projected S u v w)
    {b c : Nat} (hb : b < 9) (hc : c < 9) (y : Nat) (hy : y < 512)
    (ann : ∀ a ∈ S, dot y a = false) : dot y (errorWord u v w b c) = false := by
  have h : ∀ a, a < 9 → (y.testBit a && (errorWord u v w b c).testBit a) =
      ((y.testBit a && tT a b c) ^^ (y.testBit a && coefficient u v w a b c)) := by
    intro a ha
    unfold errorWord
    rw [bit_pack ha, Bool.and_xor_distrib_left]
  have z : xsum (fun a => y.testBit a && coefficient u v w a b c) 9 = slice y b c := by
    simp only [coefficient,left_parity]
    rw [parity_swap 9 23, ← proj.2 y hy ann b c hb hc]
    apply xsum_congr
    intro i _
    simp only [dot,right_parity,Bool.and_assoc]
  unfold dot
  rw [xsum_congr h,parity_split,z]
  exact Bool.xor_self _

def liveFirst (u v w : Leg) : Leg := fun i => if Live u v w i then u i else 0

theorem liveFirst_coeff (u v w : Leg) (a b c : Nat) :
    coefficient (liveFirst u v w) v w a b c = coefficient u v w a b c := by
  apply xsum_congr
  intro s hs
  simp only [ofFin_lt _ hs,liveFirst]
  split
  · rfl
  · next no =>
    by_cases f : u ⟨s,hs⟩ = 0
    · simp [f]
    by_cases g : v ⟨s,hs⟩ = 0
    · simp [g]
    have h : w ⟨s,hs⟩ = 0 := Decidable.byContradiction fun e => no ⟨f,g,e⟩
    simp [h]

def extend (g : Leg) (h : Nat → Nat) (i : Fin 104) : Nat :=
  if t : i.val < 23 then g ⟨i.val,t⟩ else h (i.val-23)

def corr (u v w : Leg) (i : Nat) := errorWord u v w (i/9) (i%9)
def unitB (i : Nat) : Nat := 2^(i/9)
def unitC (i : Nat) : Nat := 2^(i%9)
def eu (u v w : Leg) := extend (liveFirst u v w) (corr u v w)
def ev (v : Leg) := extend v unitB
def ew (w : Leg) := extend w unitC

theorem partition_xsum (f : Nat → Bool) (n m : Nat) :
    xsum f (n+m) = (xsum f n ^^ xsum (fun i => f (n+i)) m) := by
  induction m with
  | zero => simp [xsum]
  | succ m ih =>
    rw [← Nat.add_assoc, xsum, ih]
    simp only [xsum]
    exact Bool.xor_assoc _ _ _

theorem prefix_val (g : Leg) (h : Nat → Nat) (i : Nat) (hi : i < 23) :
    ofFin (extend g h) i = ofFin g i := by
  simp [ofFin,extend,hi,show i<104 by omega]

theorem suffix_val (g : Leg) (h : Nat → Nat) (i : Nat) (hi : i < 81) :
    ofFin (extend g h) (23+i) = h i := by
  simp [ofFin,extend,show 23+i<104 by omega,show ¬23+i<23 by omega]

theorem lift_decomp {S : List Nat} {u v w : Leg} (proj : Projected S u v w) :
    IsDecomp (eu u v w) (ev v) (ew w) := by
  constructor
  · intro i
    unfold eu ev ew extend
    by_cases e : i.val < 23
    · simp only [e,↓reduceDIte]
      refine ⟨?_,(proj.1 ⟨i.val,e⟩).2⟩
      unfold liveFirst
      split
      · exact (proj.1 _).1
      · decide
    · simp only [e,↓reduceDIte]
      refine ⟨bsum_lt _ _,?_,?_⟩
      · exact Nat.pow_lt_pow_right (show 1<(2:Nat) by decide)
          (show (i.val-23)/9<9 by have := i.isLt; omega)
      · exact Nat.pow_lt_pow_right (show 1<(2:Nat) by decide) (show (i.val-23)%9<9 by omega)
  intro a b c ha hb hc
  let term (s : Nat) := (ofFin (eu u v w) s).testBit a &&
      (ofFin (ev v) s).testBit b && (ofFin (ew w) s).testBit c
  have front : xsum term 23 = coefficient u v w a b c := by
    rw [← liveFirst_coeff]
    apply xsum_congr
    intro i hi
    unfold term eu ev ew
    rw [prefix_val _ _ i hi,prefix_val _ _ i hi,prefix_val _ _ i hi]
  let e (i : Nat) := (corr u v w i).testBit a
  have pieces : ∀ i, i < 81 → term (23+i) =
      (if i = 9*b+c then e i else false) := by
    intro i hi
    unfold term eu ev ew
    rw [suffix_val _ _ i hi,suffix_val _ _ i hi,suffix_val _ _ i hi]
    unfold unitB unitC
    rw [Nat.testBit_two_pow,Nat.testBit_two_pow]
    by_cases h : i = 9*b+c
    · have h₁ : i/9 = b := by omega
      have h₂ : i%9 = c := by omega
      rw [ite_eq_left h,h₁,h₂]
      simp [e]
    · by_cases v₁ : i/9 = b
      · have v₂ : i%9 ≠ c := by omega
        simp [h,v₂]
      · simp [h,v₁]
  have extra : xsum (fun i => term (23+i)) 81 =
      (tT a b c ^^ coefficient u v w a b c) := by
    rw [xsum_congr pieces, parity_at (i:=9*b+c) (by omega) e]
    unfold e corr
    rw [show (9*b+c)/9 = b by omega, show (9*b+c)%9 = c by omega]
    exact bit_pack ha _
  change xsum term (23+81) = _
  rw [partition_xsum,front,extra]
  cases tT a b c <;> cases coefficient u v w a b c <;> rfl


theorem outside_lift {u v w : Leg} {S : List Nat} (hz : 0 ∈ S)
    (he : ∀ b c, b < 9 → c < 9 → errorWord u v w b c ∈ S) :
    outsideCount S (eu u v w) + (killed S u v w).length ≤ 23 := by
  let front : Fin 23 → Fin 104 := fun i => ⟨i.val,by have := i.isLt; omega⟩
  let kept := fun i => decide (Live u v w i ∧ u i ∉ S)
  let L := (List.finRange 23).filter kept
  let out := (List.finRange 104).filter (fun i => decide (eu u v w i ∉ S))
  have sub : out ⊆ L.map front := by
    intro i hi
    have outS : eu u v w i ∉ S := of_decide_eq_true (List.mem_filter.mp hi).2
    unfold eu extend at outS
    by_cases first : i.val < 23
    · rw [dite_eq_left first] at outS
      let j : Fin 23 := ⟨i.val,first⟩
      have live : Live u v w j := by
        apply Decidable.byContradiction
        intro dead
        have e : liveFirst u v w j = 0 := ite_eq_right dead
        exact outS (e.symm ▸ hz)
      have eq : liveFirst u v w j = u j := ite_eq_left live
      have rest : u j ∉ S := fun h => outS (eq.symm ▸ h)
      have mem : j ∈ L := List.mem_filter.mpr
        ⟨List.mem_finRange _,decide_eq_true ⟨live,rest⟩⟩
      exact List.mem_map.mpr ⟨j,mem,rfl⟩
    · rw [dite_eq_right first] at outS
      have := i.isLt
      exact (outS (he ((i.val-23)/9) ((i.val-23)%9) (by omega) (by omega))).elim
  have nod : out.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have len := nod.length_le_of_subset sub
  rw [List.length_map] at len
  have disjoint : ∀ i, kept i = true → decide (¬Live u v w i ∨ u i ∈ S) = false := by
    intro i h
    have g : Live u v w i ∧ u i ∉ S := of_decide_eq_true h
    exact decide_eq_false (fun a => a.elim (fun e => e g.1) g.2)
  have le : L.length + (killed S u v w).length ≤ 23 :=
    Nat.le_trans (filter_disjoint _ _ (List.finRange 23) disjoint) (by simp)
  change out.length + _ ≤ _
  omega

/-- For a closed mask, an all-length Fact implies the projected rank statement. -/
theorem quotient_of_fact {S : List Nat} (hz : 0 ∈ S)
    (closed : ∀ x, x < 512 → (∀ y, y < 512 →
     (∀ a ∈ S, dot y a = false) → dot y x = false) → x ∈ S)
    {r : Nat} (h : Fact S r) : QuotientBound S r := by
  intro u v w proj
  have he : ∀ b c, b < 9 → c < 9 → errorWord u v w b c ∈ S := by
    intro b c hb hc
    exact closed _ (bsum_lt _ 9) (fun y hy ann => residual_vanish proj hb hc y hy ann)
  have out := outside_lift hz he
  have rank := h _ _ _ _ (lift_decomp proj)
  omega

end Mission53
#print axioms Mission53.quotient_of_fact
