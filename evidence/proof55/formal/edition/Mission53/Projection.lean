module
public import Mission53.Xor
/-!
Contractions and the precise rank-table interface. A quotient by S on the
first leg is measured only against functionals annihilating S. Inactive
slots, and slots whose chosen word belongs to S, contribute nothing.
-/
@[expose] public section
namespace Mission53
open AddLB
abbrev Leg := Fin 23 → Nat

def Live (u v w : Leg) (i : Fin 23) : Prop :=
  u i ≠ 0 ∧ v i ≠ 0 ∧ w i ≠ 0

instance liveDec (u v w : Leg) (i : Fin 23) : Decidable (Live u v w i) :=
  inferInstanceAs (Decidable (u i ≠ 0 ∧ v i ≠ 0 ∧ w i ≠ 0))

theorem live_cycle {u v w : Leg} {i : Fin 23} :
    Live u v w i ↔ Live v w u i :=
  ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

def dot (x y : Nat) : Bool := xsum (fun a => x.testBit a && y.testBit a) 9

def slice (y b c : Nat) : Bool := xsum (fun a => y.testBit a && tT a b c) 9

def WitnessesSlice (u v w : Leg) (y : Nat) : Prop :=
  ∀ b c, b < 9 → c < 9 →
    xsum (fun t => dot y (ofFin u t) && (ofFin v t).testBit b && (ofFin w t).testBit c) 23 =
      slice y b c

theorem slice_eq {u v w : Leg} (hd : IsDecomp u v w) (y : Nat) : WitnessesSlice u v w y := by
  intro b c hb hc
  simp only [dot, right_parity, slice]
  rw [parity_swap 23 9]
  apply xsum_congr
  intro a ha
  rw [← hd.2 a b c ha hb hc, left_parity]
  simp only [Bool.and_assoc]

def LowMasks (u v w : Leg) : Prop := ∀ t, u t < 512 ∧ v t < 512 ∧ w t < 512

def Projected (S : List Nat) (u v w : Leg) : Prop :=
  LowMasks u v w ∧ ∀ y, y < 512 → (∀ a ∈ S, dot y a = false) → WitnessesSlice u v w y

def killed (S : List Nat) (u v w : Leg) : List (Fin 23) :=
  (List.finRange 23).filter fun i => decide (¬ Live u v w i ∨ u i ∈ S)

/-- A lower bound on projected length, specialized to formulas padded to 23 slots. -/
def QuotientBound (S : List Nat) (r : Nat) : Prop :=
  ∀ u v w : Leg, Projected S u v w → (killed S u v w).length + r ≤ 23

theorem killed_bound {u v w : Leg} (hd : IsDecomp u v w) {S : List Nat} {r : Nat}
    (h : QuotientBound S r) : (killed S u v w).length + r ≤ 23 :=
  h u v w ⟨hd.1, fun y _ _ => slice_eq hd y⟩

def occupancy (S : List Nat) (u : Leg) : Nat :=
  ((List.finRange 23).filter fun i => decide (u i ∈ S)).length

theorem occupancy_bound {u v w : Leg} (hd : IsDecomp u v w) {S : List Nat} {r : Nat}
    (h : QuotientBound S r) : occupancy S u + r ≤ 23 := by
  have he := killed_bound hd h
  have hs : (List.finRange 23).filter (fun i => decide (u i ∈ S)) ⊆ killed S u v w := by
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true
      (Or.inr (of_decide_eq_true (List.mem_filter.mp hi).2))⟩
  apply Nat.le_trans _ he
  exact Nat.add_le_add_right (List.Nodup.length_le_of_subset
    (List.Pairwise.filter _ (List.nodup_finRange 23)) hs) _

/-- The three point orbits 492, 493 and 494 all have the same lower bound. -/
def PointRanks : Prop := ∀ x : Nat, 0 < x → x < 512 → QuotientBound [0,x] 21

theorem no_three {u v w : Leg} (hd : IsDecomp u v w) (hq : PointRanks)
    {x : Nat} (hx : 0 < x) (ht : x < 512) {i j k : Fin 23}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ¬Live u v w i ∨ u i = x) (hj : ¬Live u v w j ∨ u j = x)
    (hk : ¬Live u v w k ∨ u k = x) : False := by
  have hm : ∀ a, (¬Live u v w a ∨ u a = x) → a ∈ killed [0,x] u v w := by
    intro a ha
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
    exact ha.imp_right (fun e => by simp [e])
  have hs : [i,j,k] ⊆ killed [0,x] u v w := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hm _ hi
    · exact hm _ hj
    · exact hm _ hk
  have nod : [i,j,k].Nodup := by simp [hij,hik,hjk]
  have hb : 3 ≤ (killed [0,x] u v w).length := nod.length_le_of_subset hs
  have h := killed_bound hd (hq x hx ht)
  omega

theorem exists_live {u v w : Leg} (hd : IsDecomp u v w) : ∃ i, Live u v w i := by
  have ht := (hd.2 0 0 0 (by decide) (by decide) (by decide)).trans (show tT 0 0 0 = true by rfl)
  obtain ⟨i,hi,he⟩ := exists_of_xsum ht
  rw [ofFin_lt u hi, ofFin_lt v hi, ofFin_lt w hi] at he
  exact ⟨⟨i,hi⟩, fun h => by simp [h] at he, fun h => by simp [h] at he, fun h => by simp [h] at he⟩

theorem remaining_live {u v w : Leg} (hd : IsDecomp u v w) (hq : PointRanks)
    {t : Fin 23} (ht : ¬Live u v w t) : ∀ j, j ≠ t → Live u v w j := by
  intro j hj
  apply Decidable.byContradiction
  intro he
  obtain ⟨k,hk⟩ := exists_live hd
  exact no_three hd hq (Nat.pos_of_ne_zero hk.1) (hd.1 k).1 hj
    (fun e => he (e.symm ▸ hk)) (fun e => ht (e.symm ▸ hk)) (Or.inl he) (Or.inl ht) (Or.inr rfl)

def DistinctExcept (u : Leg) (t : Fin 23) : Prop :=
  ∀ i, i ≠ t → ∀ j, j ≠ t → u i = u j → i = j

theorem remaining_distinct {u v w : Leg} (hd : IsDecomp u v w) (hq : PointRanks)
    {t : Fin 23} (ht : ¬Live u v w t) : DistinctExcept u t := by
  intro i hi j hj eq
  have hl := remaining_live hd hq ht i hi
  exact Decidable.byContradiction fun e => no_three hd hq (Nat.pos_of_ne_zero hl.1)
    (hd.1 i).1 e hi hj (Or.inr rfl) (Or.inr eq.symm) (Or.inl ht)

end Mission53
#print axioms Mission53.remaining_distinct
