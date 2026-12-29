import AddLB.SLP

/-! The overlap of two spans in an arbitrary binary straight-line program.
Only the inputs must be a coordinate basis. No distinctness hypothesis on
wire values or fan-out restrictions are used. -/

namespace Signal
open AddLB

abbrev Words := Nat → Prop

structure Linear (S : Words) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x ^^^ y)

def Span (A : Words) (x : Nat) : Prop :=
  ∀ T : Words, Linear T → (∀ y, A y → T y) → T x

def InW (V D : Words) : Words := fun x => V x ∧ D x
def OutW (V D : Words) : Words := fun x => V x ∧ ¬D x
def Touch (V D : Words) : Words := fun x => InW V D x ∧
  ∃ a b, OutW V D a ∧ OutW V D b ∧ x = (a ^^^ b)

variable {n a b x y : Nat} {D T V : Words} {P : SLP}

theorem swap (a b x y : Nat) :
    ((a ^^^ b) ^^^ (x ^^^ y)) = ((a ^^^ x) ^^^ (b ^^^ y)) := by
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc b, Nat.xor_comm b x, Nat.xor_assoc]

theorem cancel (x y : Nat) : ((x ^^^ y) ^^^ y) = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem separate (hD : Linear D) (ha : D a) (hb : ¬ D b) : ¬ D (a ^^^ b) := by
  intro h
  have j := hD.add h ha
  rw [Nat.xor_comm a b, cancel] at j
  exact hb j

open Classical in
noncomputable def cut (n : Nat) (D : Words) (x : Nat) : Nat :=
  bsum (fun i => if D (2^i) then x.testBit i else false) n

theorem cut_zero (n : Nat) (D : Words) : cut n D 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [cut,testBit_bsum]

theorem cut_add (n : Nat) (D : Words) (x y : Nat) :
    cut n D (x ^^^ y) = (cut n D x ^^^ cut n D y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i < n <;> by_cases t : D (2^i) <;>
    simp [cut,testBit_bsum,Nat.testBit_xor,g,t]

theorem cut_unit (n : Nat) (D : Words) {i : Nat} (hi : i < n) :
    (D (2^i) → cut n D (2^i) = 2^i) ∧ (¬ D (2^i) → cut n D (2^i) = 0) := by
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    by_cases q : i = j
  · subst j; simp [cut,testBit_bsum,Nat.testBit_two_pow,h,hi]
  · simp [cut,testBit_bsum,Nat.testBit_two_pow,q]
  · subst j; simp [cut,testBit_bsum,h]
  · simp [cut,testBit_bsum,Nat.testBit_two_pow,q]

def Good (n : Nat) (D T : Words) (a : Nat) : Prop :=
  (D a → T (a ^^^ cut n D a)) ∧ (¬D a → T (cut n D a))

theorem gate (hD : Linear D) (hT : Linear T)
    (bound : ∀ x, Touch V D x → T x)
    (va : V a) (vb : V b) (v : V (a ^^^ b))
    (p : Good n D T a) (q : Good n D T b) : Good n D T (a ^^^ b) := by
  unfold Good
  rw [cut_add]
  by_cases i : D a
  · by_cases j : D b
    · refine ⟨fun _ => ?_,fun h => (h (hD.add i j)).elim⟩
      rw [swap]
      exact hT.add (p.1 i) (q.1 j)
    · have f := separate hD i j
      have m := bound a ⟨⟨va,i⟩,a ^^^ b,b,⟨v,f⟩,⟨vb,j⟩,(cancel a b).symm⟩
      have d := hT.add (p.1 i) m
      rw [Nat.xor_comm a, cancel] at d
      exact ⟨fun h => (f h).elim,fun _ => hT.add d (q.2 j)⟩
  · by_cases j : D b
    · have f : ¬ D (a ^^^ b) := by rw [Nat.xor_comm]; exact separate hD j i
      have eq : b = ((a ^^^ b) ^^^ a) := by rw [Nat.xor_comm a, cancel]
      have m := bound b ⟨⟨vb,j⟩,a ^^^ b,a,⟨v,f⟩,⟨va,i⟩,eq⟩
      have d := hT.add (q.1 j) m
      rw [Nat.xor_comm b, cancel] at d
      exact ⟨fun h => (f h).elim,fun _ => hT.add (p.2 i) d⟩
    · have d := hT.add (p.2 i) (q.2 j)
      exact ⟨fun h => hT.add (bound _ ⟨⟨v,h⟩,a,b,⟨va,i⟩,⟨vb,j⟩,rfl⟩) d,fun _ => d⟩

theorem propagate (hD : Linear D) (hT : Linear T)
    (bound : ∀ x, Touch V D x → T x)
    (wf : WF n P) (sub : ∀ y, IsVal n P y → V y)
    (hx : IsVal n P x) : Good n D T x := by
  induction P generalizing x with
  | nil =>
    obtain ⟨i,hi,rfl⟩ := hx
    have le : i < n := by simpa using hi
    rw [val_input _ _ le]
    constructor
    · intro d
      rw [(cut_unit n D le).1 d,Nat.xor_self]
      exact hT.zero
    · intro d
      rw [(cut_unit n D le).2 d]
      exact hT.zero
  | cons t P ih =>
    obtain ⟨u,v⟩ := t
    obtain ⟨a,b,c⟩ := show u<n+P.length ∧ v<n+P.length ∧ WF n P from wf
    have old : ∀ y, IsVal n P y → V y := by
      rintro y ⟨i,h,rfl⟩
      exact sub _ ⟨i,by simp only [List.length_cons]; omega,val_cons_lt n u v P h⟩
    have goal := sub x hx
    obtain ⟨i,h,rfl⟩ := hx
    by_cases last : i = n+P.length
    · subst i
      rw [val_head] at goal ⊢
      have p : IsVal n P (val n P u) := ⟨u,a,rfl⟩
      have q : IsVal n P (val n P v) := ⟨v,b,rfl⟩
      exact gate hD hT bound (old _ p) (old _ q) goal (ih c old p) (ih c old q)
    · simp only [List.length_cons] at h
      have k : i<n+P.length := by omega
      rw [val_cons_lt n u v P k]
      exact ih c old ⟨i,k,rfl⟩

theorem intersection (wf : WF n P) (hD : Linear D) (x : Nat) :
    (Span (InW (IsVal n P) D) x ∧ Span (OutW (IsVal n P) D) x) ↔
    Span (Touch (IsVal n P) D) x := by
  constructor
  · intro both T hT bound
    have every : ∀ {y}, IsVal n P y → Good n D T y :=
      fun h => propagate hD hT bound wf (fun _ k => k) h
    have p : T (x ^^^ cut n D x) := by
      apply both.1 (fun a => T (a ^^^ cut n D a))
      · constructor
        · simp only [cut_zero,Nat.xor_zero]; exact hT.zero
        · intro u v hu hv
          rw [cut_add,swap]
          exact hT.add hu hv
      · exact fun _ h => (every h.1).1 h.2
    have q : T (cut n D x) := by
      apply both.2 (fun a => T (cut n D a))
      · constructor
        · rw [cut_zero]; exact hT.zero
        · intro u v hu hv
          rw [cut_add]
          exact hT.add hu hv
      · exact fun _ h => (every h.1).2 h.2
    have z := hT.add p q
    rw [cancel] at z
    exact z
  · intro shared
    constructor
    · exact fun T hT m => shared T hT (fun x h => m x h.1)
    · intro T hT m
      apply shared T hT
      rintro _ ⟨_,a,b,ha,hb,rfl⟩
      exact hT.add (m a ha) (m b hb)
end Signal
#print axioms Signal.intersection
