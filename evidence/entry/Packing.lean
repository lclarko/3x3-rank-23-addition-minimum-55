import Signal
namespace Signal
open AddLB Classical

variable {D E V : Words} {x y a b : Nat}

theorem same (h : Linear D) (t : D (a ^^^ b)) (z : Nat) :
    D (a ^^^ z) ↔ D (b ^^^ z) := by
  constructor
  · intro p
    have k := h.add t p
    rw [swap,Nat.xor_self,Nat.zero_xor] at k
    exact k
  · intro p
    have t' := t
    rw [Nat.xor_comm] at t'
    have k := h.add t' p
    rw [swap,Nat.xor_self,Nat.zero_xor] at k
    exact k

noncomputable def pick (U : Words) : Nat :=
  if h : ∃ z, U z then h.choose else 0

theorem chosen {U : Words} (h : ∃ z, U z) : U (pick U) := by
  simp only [pick,dite_eq_left h]
  exact h.choose_spec

/-- A coset representative, preferring a target to any extra wire. -/
noncomputable def center (D A : Words) (a : Nat) : Nat :=
  pick (fun y => D (a ^^^ y) ∧ ((∃ z, A z ∧ D (a ^^^ z)) → A y))

theorem same_center (A : Words) (h : Linear D) (t : D (a ^^^ b)) :
    center D A a = center D A b := by
  unfold center
  congr 1
  funext y
  simp only [same h t]

def Clash (D A : Words) : Prop := ∃ x y, A x ∧ A y ∧ x ≠ y ∧ D (x ^^^ y)

theorem preferred {A : Words} (h : Linear D) (no : ¬ Clash D A) (ha : A a) :
    center D A a = a := by
  have zero : D (a ^^^ a) := by rw [Nat.xor_self]; exact h.zero
  have e : ∃ z, A z ∧ D (a ^^^ z) := ⟨a,ha,zero⟩
  have sel : D (a ^^^ center D A a) ∧ A (center D A a) := by
    have p := chosen (U:=fun y => D (a ^^^ y) ∧ ((∃ z, A z ∧ D (a ^^^ z)) → A y))
      ⟨a,zero,fun _ => ha⟩
    exact ⟨p.1,p.2 e⟩
  apply Classical.byContradiction
  intro diff
  exact no ⟨a,_,ha,sel.2,Ne.symm diff,sel.1⟩

def sums : List Nat → List Nat
  | [] => [0]
  | x::xs => sums xs ++ (sums xs).map (fun y => x ^^^ y)

theorem size_sums (xs : List Nat) : (sums xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a _ h => simp [sums,h,Nat.pow_succ,Nat.mul_two]

theorem sum_cons {xs : List Nat} :
    x ∈ sums (a::xs) ↔ x ∈ sums xs ∨ ∃ y ∈ sums xs, (a ^^^ y) = x := by
  simp only [sums,List.mem_append,List.mem_map]

theorem closed_sums (xs : List Nat) : Linear (fun t => t ∈ sums xs) := by
  induction xs with
  | nil =>
    constructor
    · simp [sums]
    · intro u v h k
      simp [sums] at h k
      simp [sums,h,k]
  | cons a l ih =>
    constructor
    · exact sum_cons.mpr (.inl ih.zero)
    · intro u v h k
      rw [sum_cons] at h k ⊢
      rcases h with p | ⟨s,p,rfl⟩ <;> rcases k with q | ⟨t,q,rfl⟩
      · exact .inl (ih.add p q)
      · exact .inr ⟨_,ih.add p q,by rw [←Nat.xor_assoc,Nat.xor_comm a u,Nat.xor_assoc]⟩
      · exact .inr ⟨_,ih.add p q,by rw [Nat.xor_assoc]⟩
      · rw [swap,Nat.xor_self,Nat.zero_xor]
        exact .inl (ih.add p q)

theorem one_sum {xs : List Nat} (h : x∈xs) : x∈sums xs := by
  induction xs with
  | nil => contradiction
  | cons a w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact sum_cons.mpr (.inr ⟨0,(closed_sums w).zero,Nat.xor_zero _⟩)
    · exact sum_cons.mpr (.inl (ih h))

theorem sparse {A : Words} {f : List Nat}
    (h : Linear D) (no : ¬ Clash D A)
    (extra : ∀ x, OutW V D x → A x ∨ x∈f) :
    ∃ L : List Nat, L.length = 2^f.length ∧ ∀ x, Span (Touch V D) x → x∈L := by
  let delta := fun a => a ^^^ center D A a
  let l := f.map delta
  have closed := closed_sums l
  have offset : ∀ z, OutW V D z → delta z ∈ sums l := by
    intro z hz
    rcases extra z hz with k | k
    · unfold delta
      rw [preferred h no k,Nat.xor_self]
      exact closed.zero
    · exact one_sum (List.mem_map.mpr ⟨z,k,rfl⟩)
  refine ⟨sums l,by simp only [size_sums,l,List.length_map],?_⟩
  intro x p
  apply p _ closed
  rintro _ ⟨t,a,b,ha,hb,rfl⟩
  have k := closed.add (offset a ha) (offset b hb)
  change ((a ^^^ center D A a) ^^^ (b ^^^ center D A b)) ∈ sums l at k
  rw [same_center A h t.2,swap,Nat.xor_self,Nat.xor_zero] at k
  exact k

/-- No distinctness assumed of either bound list. -/
theorem packing {d reps allowed : List Nat}
    (h : Linear E) (nd : d.Nodup)
    (cover : ∀ x∈d, ∃ y∈reps, E (x ^^^ y))
    (diff : ∀ x∈d, ∀ y∈d, E (x ^^^ y) → (x ^^^ y)∈allowed) :
    d.length ≤ reps.length * allowed.length := by
  let f := fun b => pick (fun a => a∈d ∧ E (a ^^^ b))
  let g := fun b => allowed.map (fun t => t ^^^ f b)
  have len : ∀ r : List Nat, (r.flatMap g).length = r.length * allowed.length := by
    intro r
    induction r with
    | nil => simp
    | cons i r ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm];simp [g]
  rw [←len]
  apply nd.length_le_of_subset
  intro a ha
  obtain ⟨b,hb,c⟩ := cover a ha
  have p : f b ∈ d ∧ E (f b ^^^ b) := chosen (U:=fun y => y∈d ∧ E (y ^^^ b)) ⟨a,ha,c⟩
  have hit := h.add c p.2
  rw [swap,Nat.xor_self,Nat.xor_zero] at hit
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨_,diff a ha _ p.1 hit,cancel a (f b)⟩⟩
end Signal
#print axioms Signal.sparse
#print axioms Signal.packing
