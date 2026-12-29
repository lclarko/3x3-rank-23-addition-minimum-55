module
public import Mission53.Projection
public import Mission53.Count
/-!
With one dead product there are 22 different live labels on each side.
Any thirteen gates computing them has an indispensable last output. Replace
that nonzero slot and the dead slot by the two parents with equal companions.
The resulting 23 active products have one side computed in twelve gates.
-/
@[expose] public section
namespace Mission53
open AddLB

theorem wire_bound {u : Leg} {t : Fin 23} (hd : DistinctExcept u t)
    (P : SLP) (hp : ∀ j, j ≠ t → IsVal 9 P (u j)) : 13 ≤ P.length := by
  let sk : Fin 22 → Fin 23 := fun s => ⟨if s.val < t.val then s.val else s.val+1, by
    have := s.isLt; split <;> omega⟩
  have ne : ∀ j, sk j ≠ t := by
    intro j
    intro e
    have h := congrArg Fin.val e
    simp only [sk] at h
    split at h <;> omega
  have ex : ∀ j, ∃ i, i < 9+P.length ∧ val 9 P i = u (sk j) :=
    fun j => hp _ (ne j)
  let f : Nat → Nat := fun i => if h : i < 22 then Classical.choose (ex ⟨i,h⟩) else 0
  have desc : ∀ i (h : i < 22), f i < 9+P.length ∧ val 9 P (f i) = u (sk ⟨i,h⟩) := by
    intro i hi
    simp only [f, dite_eq_left hi]
    exact Classical.choose_spec (ex ⟨i,hi⟩)
  have hv : 22 ≤ 9+P.length := by
    apply count_injection f (fun i hi => (desc i hi).1)
    intro i hi j hj he
    have eq := (desc i hi).2.symm.trans ((congrArg (val 9 P) he).trans (desc j hj).2)
    have h := congrArg Fin.val (hd _ (ne _) _ (ne _) eq)
    simp only [sk] at h
    split at h <;> split at h <;> omega
  omega

theorem mask_size (P : SLP) (wf : WF 9 P) (i : Nat) (hi : i < 9+P.length) :
    val 9 P i < 2^9 := by
  induction P generalizing i with
  | nil =>
    have lt : i < 9 := by simpa using hi
    rw [val_input 9 [] lt]
    exact Nat.pow_lt_pow_right (by decide) lt
  | cons gate P ih =>
    obtain ⟨a,b⟩ := gate
    rcases wf with ⟨ha,hb,hp⟩
    by_cases e : i = 9+P.length
    · subst i
      rw [val_head]
      exact Nat.xor_lt_two_pow (ih hp a ha) (ih hp b hb)
    · have hi' : i < 9+P.length := by simp only [List.length_cons] at hi; omega
      rw [val_cons_lt _ _ _ _ hi']
      exact ih hp _ hi'

def splitFirst (u : Leg) (i j : Fin 23) (a b : Nat) : Leg :=
  fun t => if t = i then a else if t = j then b else u t

def copySlot (v : Leg) (i j : Fin 23) : Leg :=
  fun t => if t = j then v i else v t

theorem split_hd {u v w : Leg} (hd : IsDecomp u v w)
    {i j : Fin 23} (hij : i ≠ j) (hj : ¬Live u v w j)
    {a b : Nat} (ha : a < 512) (hb : b < 512) (hs : u i = a ^^^ b) :
    IsDecomp (splitFirst u i j a b) (copySlot v i j) (copySlot w i j) := by
  constructor
  · intro t
    by_cases ei : t = i
    · subst t; simpa [splitFirst, copySlot, hij] using And.intro ha (hd.1 i).2
    by_cases ej : t = j
    · subst t; simpa [splitFirst, copySlot, Ne.symm hij] using And.intro hb (hd.1 i).2
    simpa [splitFirst, copySlot, ei, ej] using hd.1 t
  intro α β γ hα hβ hγ
  let d := b.testBit α && (v i).testBit β && (w i).testBit γ
  have gone : ((u j).testBit α && (v j).testBit β && (w j).testBit γ) = false := by
    by_cases h : u j = 0
    · simp [h]
    by_cases f : v j = 0
    · simp [f]
    have e : w j = 0 := by
      apply Decidable.byContradiction
      intro hw
      exact hj ⟨h,f,hw⟩
    simp [e]
  let old (t : Nat) := (ofFin u t).testBit α && (ofFin v t).testBit β && (ofFin w t).testBit γ
  let fresh (t : Nat) := (ofFin (splitFirst u i j a b) t).testBit α &&
    (ofFin (copySlot v i j) t).testBit β && (ofFin (copySlot w i j) t).testBit γ
  let δ (k : Fin 23) (t : Nat) := if t = k.val then d else false
  have replace : ∀ t, t < 23 → fresh t = ((old t ^^ δ i t) ^^ δ j t) := by
    intro t ht
    unfold fresh old δ
    simp only [ofFin_lt _ ht]
    by_cases ht1 : t = i.val
    · subst t
      simp only [splitFirst,copySlot,hij, Fin.val_inj, hs, Nat.testBit_xor,
        ↓reduceIte, Bool.xor_false, d]
      cases a.testBit α <;> cases b.testBit α <;> cases (v i).testBit β <;> cases (w i).testBit γ <;> rfl
    by_cases ht2 : t = j.val
    · subst t
      simp [splitFirst,copySlot,Ne.symm hij,gone,Fin.val_inj,d]
    · have ei : (⟨t,ht⟩ : Fin 23) ≠ i := fun e => ht1 (congrArg Fin.val e)
      have ej : (⟨t,ht⟩ : Fin 23) ≠ j := fun e => ht2 (congrArg Fin.val e)
      simp [splitFirst,copySlot,ei,ej,ht1,ht2]
  have one (k : Fin 23) : xsum (δ k) 23 = d := parity_at k.isLt (fun _ => d)
  change xsum fresh 23 = _
  rw [xsum_congr replace, parity_split, parity_split, one, one]
  change ((xsum _ 23 ^^ d) ^^ d) = _
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact hd.2 _ _ _ hα hβ hγ


/-- The active binary statement used by the lower-bound argument. -/
def ActiveSideBound : Prop :=
  ∀ u v w : Leg, IsDecomp u v w → (∀ j, Live u v w j) →
    LGe 9 (fun x => ∃ j, u j = x) 13

/-- Outside a single inactive slot the forward cost is even at least fourteen. -/
theorem lifted_side (active : ActiveSideBound) (hq : PointRanks)
    {u v w : Leg} (hd : IsDecomp u v w) {j : Fin 23} (hj : ¬ Live u v w j)
    (P : SLP) (wf : WF 9 P) (hp : ∀ s, s ≠ j → IsVal 9 P (u s)) : 14 ≤ P.length := by
  have distinct := remaining_distinct hd hq hj
  have present := remaining_live hd hq hj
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

end Mission53
#print axioms Mission53.lifted_side
