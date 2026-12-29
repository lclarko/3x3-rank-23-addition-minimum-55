/- Adapted for this paper from T. S. Tomar, additions_lean, v1.0 (Apache-2.0).
   Changes include deletion of a zero term following the summation argument in Bilinear.
   See proof/AddLB/LICENSE and RIGHTS.md. -/
module
public import Mission53.Original

/-! Integer transfer using only RR.Inputs, ActiveSideBound, and Repeated22.
The distinct-side split argument is adapted from Mission53.Split.lifted_side
with its exact local liveness and distinctness hypotheses exposed. Deleting a
dead slot adapts AddLB.Bilinear's xsum_skip argument without importing its rank
premise. No PointRanks, noDecomp22, or stronger rank bounds are assumed. -/
@[expose] public section
namespace Mission53.RR
open AddLB

/-- A repeated label in an active 22-term leg costs at least fourteen gates. -/
def Repeated22 : Prop := ∀ u : Fin 22 → Nat, ActiveLeg u →
  (∃ i j, i ≠ j ∧ u i = u j) → LGe 9 (fun x => ∃ i, u i = x) 14

theorem lifted_distinct (active : ActiveSideBound)
    {u v w : Leg} (hd : IsDecomp u v w) {j : Fin 23} (hj : ¬ Live u v w j)
    (distinct : DistinctExcept u j) (present : ∀ i, i ≠ j → Live u v w i)
    (P : SLP) (wf : WF 9 P) (hp : ∀ s, s ≠ j → IsVal 9 P (u s)) : 14 ≤ P.length := by
  have len := wire_bound distinct P hp
  by_cases enough : 14 ≤ P.length
  · exact enough
  cases P with
  | nil => simp at len
  | cons head Q =>
    obtain ⟨a,b⟩ := head
    simp only [List.length_cons] at len enough ⊢
    rcases wf with ⟨ha,hb,hqf⟩
    have missing : ∃ i, i ≠ j ∧ ¬ IsVal 9 Q (u i) := by
      apply Classical.byContradiction
      intro e
      have all : ∀ i, i ≠ j → IsVal 9 Q (u i) := by
        intro i hij
        exact Classical.byContradiction (fun h => e ⟨i,hij,h⟩)
      have bound := wire_bound distinct Q all
      omega
    obtain ⟨i,hij,miss⟩ := missing
    have old_or_last : ∀ s, s ≠ j →
        IsVal 9 Q (u s) ∨ u s = val 9 Q a ^^^ val 9 Q b := by
      intro s hs
      obtain ⟨t,ht,et⟩ := hp s hs
      simp only [List.length_cons] at ht
      by_cases h : t < 9 + Q.length
      · rw [val_cons_lt _ _ _ _ h] at et
        exact Or.inl ⟨t,h,et⟩
      · have ee : t = 9 + Q.length := by omega
        rw [ee,val_head] at et
        exact Or.inr et.symm
    have eq := (old_or_last i hij).resolve_left miss
    have na : val 9 Q a ≠ 0 := by
      intro h
      apply miss
      refine ⟨b,hb,?_⟩
      rw [eq,h,Nat.zero_xor]
    have nb : val 9 Q b ≠ 0 := by
      intro h
      apply miss
      refine ⟨a,ha,?_⟩
      rw [eq,h,Nat.xor_zero]
    have hs := split_hd hd hij hj (mask_size Q hqf a ha) (mask_size Q hqf b hb) eq
    have alive : ∀ s, Live (splitFirst u i j (val 9 Q a) (val 9 Q b))
        (copySlot v i j) (copySlot w i j) s := by
      intro s
      by_cases e : s = i
      · subst s
        simpa [Live, splitFirst, copySlot, hij] using And.intro na (present i hij).2
      by_cases f : s = j
      · subst s
        simpa [Live, splitFirst, copySlot, Ne.symm hij] using And.intro nb (present i hij).2
      simpa [Live,splitFirst,copySlot,e,f] using present s f
    have inQ : Computes 9 Q (fun x => ∃ s, splitFirst u i j (val 9 Q a) (val 9 Q b) s = x) := by
      refine ⟨hqf,?_⟩
      rintro _ ⟨s,rfl⟩
      by_cases e : s = i
      · rw [splitFirst, ite_eq_left e]
        exact ⟨a,ha,rfl⟩
      by_cases g : s = j
      · rw [splitFirst, ite_eq_right e, ite_eq_left g]
        exact ⟨b,hb,rfl⟩
      rw [splitFirst, ite_eq_right e, ite_eq_right g]
      exact (old_or_last s g).resolve_right (fun bad => e (distinct s g i hij (bad.trans eq.symm)))
    have contradiction := active _ _ _ hs alive Q inQ
    omega


/-- Enumerate every slot except the deleted one, preserving order. -/
def skip (t : Fin 23) (s : Fin 22) : Fin 23 :=
  ⟨if s.val < t.val then s.val else s.val+1, by have := s.isLt; split <;> omega⟩

theorem skip_ne (t : Fin 23) (s : Fin 22) : skip t s ≠ t := by
  intro he
  have hv := congrArg Fin.val he
  simp only [skip] at hv
  split at hv <;> omega

theorem skip_surj (t i : Fin 23) (hi : i ≠ t) : ∃ s, skip t s = i := by
  by_cases hlt : i.val < t.val
  · have hib : i.val < 22 := by have := t.isLt; omega
    refine ⟨⟨i.val,hib⟩, ?_⟩
    apply Fin.ext
    simp [skip, hlt]
  · have hgt : t.val < i.val := by
      have hn : i.val ≠ t.val := fun he => hi (Fin.ext he)
      omega
    have hib : i.val-1 < 22 := by have := i.isLt; omega
    refine ⟨⟨i.val-1,hib⟩, ?_⟩
    apply Fin.ext
    simp only [skip]
    have hnot : ¬ i.val-1 < t.val := by omega
    rw [ite_eq_right hnot]
    omega

/-- Removing a genuinely zero tensor summand preserves every Brent equation. -/
theorem delete_dead {u v w : Leg} (hd : IsDecomp u v w) (t : Fin 23)
    (ht : ¬ Live u v w t) :
    IsDecomp (fun s => u (skip t s)) (fun s => v (skip t s)) (fun s => w (skip t s)) := by
  have hsk : ∀ (f : Fin 23 → Nat) (s : Nat), s < 22 →
      ofFin (fun s' : Fin 22 => f (skip t s')) s =
        ofFin f (if s < t.val then s else s+1) := by
    intro f s hs
    rw [ofFin_lt _ hs, ofFin_lt f (by split <;> omega)]
    rfl
  refine ⟨fun s => hd.1 (skip t s), ?_⟩
  intro α β γ hα hβ hγ
  have gone : ((ofFin u t.val).testBit α && (ofFin v t.val).testBit β &&
      (ofFin w t.val).testBit γ) = false := by
    rw [ofFin_lt u t.isLt, ofFin_lt v t.isLt, ofFin_lt w t.isLt]
    by_cases hu : u t = 0
    · simp [hu]
    by_cases hv : v t = 0
    · simp [hv]
    have hw : w t = 0 := by
      apply Decidable.byContradiction
      intro hw
      exact ht ⟨hu,hv,hw⟩
    simp [hw]
  rw [← hd.2 α β γ hα hβ hγ, xsum_skip _ 22 t.val t.isLt gone]
  apply xsum_congr
  intro s hs
  rw [hsk u s hs, hsk v s hs, hsk w s hs]

/-- A 22-label side left by deleting a dead slot costs at least fourteen:
    distinct sides split into an active 23-term side; repeated sides use rep. -/
theorem dead_side (inputs : Inputs) (active : ActiveSideBound) (rep : Repeated22)
    {u v w : Leg} (hd : IsDecomp u v w) {t : Fin 23} (ht : ¬ Live u v w t)
    (P : SLP) (wf : WF 9 P) (hp : ∀ s, s ≠ t → IsVal 9 P (u s)) :
    14 ≤ P.length := by
  classical
  have present := other_live inputs hd ht
  by_cases distinct : DistinctExcept u t
  · exact lifted_distinct active hd ht distinct present P wf hp
  · have pair : ∃ i, i ≠ t ∧ ∃ j, j ≠ t ∧ u i = u j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro none
      apply distinct
      intro i hi j hj he
      apply Classical.byContradiction
      intro hne
      exact none ⟨i,hi,j,hj,he,hne⟩
    obtain ⟨i,hi,j,hj,he,hij⟩ := pair
    obtain ⟨a,ha⟩ := skip_surj t i hi
    obtain ⟨b,hb⟩ := skip_surj t j hj
    have hactive : ActiveLeg (fun s => u (skip t s)) :=
      ⟨fun s => v (skip t s), fun s => w (skip t s), delete_dead hd t ht,
        fun s => present (skip t s) (skip_ne t s)⟩
    have repeated : ∃ a b : Fin 22, a ≠ b ∧ u (skip t a) = u (skip t b) := by
      refine ⟨a,b,?_,?_⟩
      · intro hab
        exact hij (ha.symm.trans ((congrArg (skip t) hab).trans hb))
      · rw [ha,hb]; exact he
    apply rep _ hactive repeated P
    refine ⟨wf, ?_⟩
    rintro x ⟨s,rfl⟩
    exact hp (skip t s) (skip_ne t s)

/-- Reduction of an input tape only needs nonzero factors away from the dead slot. -/
theorem input_dead (inputs : Inputs) (side : ActiveSideBound) (rep : Repeated22)
    (x : Fin 23 → Nat → Int) (P : ZSLP)
    (hp : ZComputes 9 P (fun z => ∃ s, x s = z))
    {v w : Leg} (hd : IsDecomp (binary x) v w) {t : Fin 23}
    (ht : ¬ Live (binary x) v w t) : 14 ≤ P.length := by
  obtain ⟨wf,_,hcount,_⟩ := zred_spec 9 P hp.1
  have hc := dead_side inputs side rep hd ht _ wf (fun i hi =>
    zred_isVal hp.1 (hp.2 (x i) ⟨i,rfl⟩) (other_live inputs hd ht i hi).1)
  exact Nat.le_trans hc hcount

/-- The inactive case has the sharper costs 14 + 14 + 27. -/
theorem dead_Z_cost (inputs : Inputs) (side : ActiveSideBound) (rep : Repeated22)
    (A : BilinAlgZ) {t : Fin 23}
    (ht : ¬ Live (binary A.u) (binary A.v) (binary A.w) t) :
    14 ≤ A.PA.length ∧ 14 ≤ A.PB.length ∧ 27 ≤ A.PC.length := by
  have hd : IsDecomp (binary A.u) (binary A.v) (binary A.w) := isDecomp_red A.decomp
  have dv := isDecomp_cyc hd
  have dw := isDecomp_cyc dv
  have hn : ¬ Live (binary A.v) (binary A.w) (binary A.u) t :=
    fun e => ht (live_cycle.mpr e)
  have hm : ¬ Live (binary A.w) (binary A.u) (binary A.v) t :=
    fun e => hn (live_cycle.mpr e)
  have ha := input_dead inputs side rep A.u A.PA A.hA hd ht
  have hb := input_dead inputs side rep A.v A.PB A.hB dv hn
  obtain ⟨Q,wf,hc,hvals⟩ := ztranspose_except A t
    (fun j hj => (other_live inputs hd ht j hj).2.2)
  have hw := dead_side inputs side rep dw hm Q wf hvals
  exact ⟨ha,hb,by omega⟩

theorem inactive_ge55 (inputs : Inputs) (side : ActiveSideBound) (rep : Repeated22)
    (A : BilinAlgZ) {t : Fin 23}
    (ht : ¬ Live (binary A.u) (binary A.v) (binary A.w) t) : 55 ≤ A.additions := by
  obtain ⟨ha,hb,hc⟩ := dead_Z_cost inputs side rep A ht
  unfold BilinAlgZ.additions
  omega

/-- Original RR bounds and the two explicit side premises suffice for integer
    rank-23 algorithms, including algorithms whose binary reduction has a dead slot. -/
theorem from_original (h : Inputs) (side : ActiveSideBound) (rep : Repeated22)
    (A : BilinAlgZ) : 53 ≤ A.additions := by
  by_cases active : ∀ t, Live (binary A.u) (binary A.v) (binary A.w) t
  · exact active_Z_cost side A active
  · obtain ⟨t,ht⟩ := Classical.not_forall.mp active
    have lower := inactive_ge55 h side rep A ht
    omega

end Mission53.RR

#print axioms Mission53.RR.lifted_distinct
#print axioms Mission53.RR.delete_dead
#print axioms Mission53.RR.dead_side
#print axioms Mission53.RR.dead_Z_cost
#print axioms Mission53.RR.from_original
