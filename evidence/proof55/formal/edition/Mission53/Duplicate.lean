module
public import Mission53.Cross12
/-!
For an active 22-term identity, duplicate any selected word by splitting
its companion. A capacity c on the resulting active 23-term lists therefore
becomes c−1 everywhere a word of the 22-term list occurs.
-/
@[expose] public section
namespace Mission53.RR
open AddLB

abbrev ShortLeg := Fin 22 → Nat

def grow (u : ShortLeg) (x : Nat) : Leg :=
  fun s => if h : s.val < 22 then u ⟨s.val,h⟩ else x

def duplicate (u : ShortLeg) (p : Fin 22) : Leg := grow u (u p)

def two (x : Nat) : Nat := if x = 1 then 2 else 1

def fork (v : ShortLeg) (p : Fin 22) : Leg :=
  grow (fun i => if i = p then v p ^^^ two (v p) else v i) (two (v p))

theorem split_legal : ∀ x, x < 512 → x ≠ 0 →
    (x ^^^ two x) < 512 ∧ two x < 512 ∧ (x ^^^ two x) ≠ 0 ∧ two x ≠ 0 := by decide +kernel

theorem duplicate_head (u : ShortLeg) (p : Fin 22) (s : Nat) (hs : s<22) :
    ofFin (duplicate u p) s = ofFin u s := by simp [ofFin,duplicate,grow,hs,show s<23 by omega]

theorem duplicate_hd {u v w : ShortLeg} (h : IsDecomp u v w)
    (a : ∀ i, u i ≠ 0 ∧ v i ≠ 0 ∧ w i ≠ 0) (p : Fin 22) :
    IsDecomp (duplicate u p) (fork v p) (duplicate w p) := by
  obtain ⟨small,small',_,_⟩ := split_legal _ (h.1 p).2.1 (a p).2.1
  constructor
  · intro i
    by_cases hi : i.val < 22
    · simp only [duplicate, fork, grow, hi, ↓reduceDIte]
      refine ⟨(h.1 ⟨i.val,hi⟩).1,?_,(h.1 ⟨i.val,hi⟩).2.2⟩
      split
      · exact small
      · exact (h.1 _).2.1
    · simp only [duplicate, fork, grow, hi, ↓reduceDIte]
      exact ⟨(h.1 p).1,small',(h.1 p).2.2⟩
  intro i j k hi hj hk
  let old (s : Nat) := (ofFin u s).testBit i && (ofFin v s).testBit j && (ofFin w s).testBit k
  let post (s : Nat) := (ofFin (duplicate u p) s).testBit i &&
    (ofFin (fork v p) s).testBit j && (ofFin (duplicate w p) s).testBit k
  let delta := (u p).testBit i && (two (v p)).testBit j && (w p).testBit k
  have changeOne : ∀ s, s < 22 → post s = (old s ^^ (if s = p.val then delta else false)) := by
    intro s hs
    unfold post old
    rw [duplicate_head _ _ s hs,duplicate_head _ _ s hs,ofFin_lt _ (show s < 23 by omega)]
    by_cases eq : s = p.val
    · subst s
      simp only [fork,grow, p.isLt, ofFin_lt _ p.isLt, ↓reduceDIte, ↓reduceIte, Nat.testBit_xor, delta]
      cases (u p).testBit i <;> cases (v p).testBit j <;>
        cases (w p).testBit k <;> cases (two (v p)).testBit j <;> rfl
    · have ne : (⟨s,hs⟩ : Fin 22) ≠ p := fun e => eq (congrArg Fin.val e)
      simp [fork,grow,hs,ne,eq,ofFin]
  have endSlot : post 22 = delta := by rfl
  have original : xsum old 22 = tT i j k := h.2 i j k hi hj hk
  change (xsum post 22 ^^ post 22) = _
  rw [xsum_congr changeOne,parity_split,parity_at p.isLt (fun _ => delta),
    endSlot, original,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem duplicate_active {u : ShortLeg} (hu : ActiveLeg u) (p : Fin 22) :
    ActiveLeg (duplicate u p) := by
  obtain ⟨v,w,h,a⟩ := hu
  obtain ⟨_,_,nz,nz'⟩ := split_legal _ (h.1 p).2.1 (a p).2.1
  refine ⟨fork v p,duplicate w p,duplicate_hd h a p,?_⟩
  intro i
  by_cases hi : i.val < 22
  · simp only [duplicate, fork, grow, hi, ↓reduceDIte]
    refine ⟨(a ⟨i.val,hi⟩).1,?_,(a ⟨i.val,hi⟩).2.2⟩
    split
    · exact nz
    · exact (a _).2.1
  · simp only [duplicate, fork, grow, hi, ↓reduceDIte]
    exact ⟨(a p).1,nz',(a p).2.2⟩

end Mission53.RR
#print axioms Mission53.RR.duplicate_active
