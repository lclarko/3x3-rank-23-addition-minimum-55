import Zone
namespace Signal
open Classical AddLB

theorem unique {a b : Nat} {xs : List Nat} (size : xs.length≤1) (p : a∈xs) (q : b∈xs) :
    a=b := by
  cases xs with
  | nil => contradiction
  | cons x l =>
    have g : l=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at size;omega)
    subst l; simp at p q; exact p.trans q.symm

theorem single_visible {X : Words} {A : List Nat} {x : Nat}
    (h : ∀ y∈A, ¬X y → y=x) :
    visible X A ≤ A.count x := by
  induction A with
  | nil => simp [visible]
  | cons a l ih =>
    have k := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    by_cases c : X a
    · rw [visible,ite_eq_left c,List.count_cons]; split <;> omega
    · have b := h a (by simp) c
      subst a
      simp [visible,c]; omega

theorem needs_pair {P : SLP} {L : List Nat} {x : Nat}
    (wf : WF 9 P) (list : ∀ y∈L, IsVal 9 P y)
    (h : Dense L) (mem : x∈L) (num : L.count x ≤ 2) :
    ∃ a b, IsVal 9 P a ∧ IsVal 9 P b ∧ a≠0 ∧ b≠0 ∧ (a ^^^ b) = x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,lo,eq,only⟩ := isolated wf (list x mem)
    (fun a b p q e => Classical.byContradiction (fun none =>
       no ⟨a,b,p,q,fun ha => none (.inl ha),fun hb => none (.inr hb),e⟩))
  let X : Words := fun y => y.testBit i = false
  have lin : Linear X := by
    constructor
    · exact Nat.zero_testBit i
    · intro a b pa pb
      unfold X at *
      rw [Nat.testBit_xor,pa,pb];rfl
  have v := single_visible (X:=X) (A:=L) (x:=x) (by
    intro y hy d
    exact only y (list y hy) (by simpa [X] using d))
  obtain ⟨reps,cover,c1,_⟩ := h X lin
  have le := c1 (by omega)
  have small : 2^i<512 := Nat.pow_lt_pow_right (by decide : 1<2) lo
  obtain ⟨a,ha,pa⟩ := cover 0 (by decide)
  obtain ⟨b,hb,pb⟩ := cover _ small
  have same := unique le ha hb
  subst b
  rw [Nat.zero_xor] at pa
  have u := lin.add pb pa
  rw [cancel] at u
  simp [X] at u

/-- A fixed-point-free involution cannot preserve an odd triple. -/
theorem odd_three {x y z e : Nat} (xy : x≠y) (yz : y≠z) (zx : z≠x) (ne : e≠0)
    (closed : ∀ a, a=x ∨ a=y ∨ a=z →
       (a ^^^ e)=x ∨ (a ^^^ e)=y ∨ (a ^^^ e)=z) : False := by
  let f := fun t => t ^^^ e
  have back : ∀ k, f (f k) = k := fun k => cancel k e
  have fixed : ∀ a, f a ≠ a := by
    intro a h
    have k := congrArg (fun b => b ^^^ a) h
    change ((a ^^^ e) ^^^ a) = (a ^^^ a) at k
    rw [Nat.xor_comm a e,cancel,Nat.xor_self] at k
    exact ne k
  have cx : f x=x ∨ f x=y ∨ f x=z := closed x (by simp)
  have cy : f y=x ∨ f y=y ∨ f y=z := closed y (by simp)
  have cz : f z=x ∨ f z=y ∨ f z=z := closed z (by simp)
  have := back x; have := back y; have := back z
  have := fixed x; have := fixed y; have := fixed z
  grind

namespace Zone
variable {z : Zone}

/-- Three different doubled labels spanning three dimensions and at most two
    other wires besides all distinct targets. -/
structure Three (z : Zone) where
  size : z.points.length = 8
  slots : z.ins.length = 6
  x : Nat
  y : Nat
  w : Nat
  xy : x ≠ y
  yw : y ≠ w
  wx : w ≠ x
  support : ∀ t, t∈z.ins ↔ t=x ∨ t=y ∨ t=w
  twice : ∀ t∈z.ins, z.ins.count t = 2
  free : ∀ u∈z.ins, ∀ v∈z.ins, (u ^^^ v) ∉ z.ins
  budget : z.a.length+z.b.length ≤ 2

theorem via_helper (p : Three z) (le : z.a.length≤1) {t : Nat}
    (ht : t∈z.ins) (far : ¬z.B t) :
    ∃ e∈z.a, e≠0 ∧ (t ^^^ e)∈z.ins := by
  have tv := (z.in_val t ht).2
  have nz : t ≠ 0 := by
    intro h
    apply p.free t ht t ht
    rw [Nat.xor_self,←h]
    exact ht
  have absent : t ∉ z.out := fun h => (z.out_val t h).2 tv
  have num : (z.ins++z.out).count t ≤ 2 := by
    rw [List.count_append,p.twice t ht,List.count_eq_zero_of_not_mem absent];exact Nat.le_refl _
  obtain ⟨a,b,va,vb,na,nb,h⟩ := needs_pair z.wf (L:=z.ins++z.out)
    (fun x hx => (List.mem_append.mp hx).elim (fun q => (z.in_val x q).1)
        (fun q => (z.out_val x q).1)) z.dense (List.mem_append.mpr (.inl ht)) num
  have both : z.D a ∧ z.D b := by
    have f : z.D (a ^^^ b) := h.symm ▸ tv
    by_cases u : z.D a
    · exact ⟨u,Classical.byContradiction (fun v => separate z.linear u v f)⟩
    · by_cases v : z.D b
      · rw [Nat.xor_comm] at f
        exact (separate z.linear v u f).elim
      · exact (far ⟨z.in_val t ht,a,b,⟨va,u⟩,⟨vb,v⟩,h.symm⟩).elim
  rcases z.in_all _ ⟨va,both.1⟩ with qa|qa <;> rcases z.in_all _ ⟨vb,both.2⟩ with qb|qb
  · exact (p.free _ qa _ qb (h.symm ▸ ht)).elim
  · exact ⟨b,qb,nb,by rw [←h,cancel]; exact qa⟩
  · exact ⟨a,qa,na,by rw [←h,Nat.xor_comm a b,cancel]; exact qb⟩
  · have same := unique le qa qb
    subst b
    rw [Nat.xor_self] at h
    exact (nz h.symm).elim

theorem three_collision (p : Three z) : z.clash := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,⟨c1,c2,c3⟩,prod,_⟩ := z.range_bound no
  have slots := p.slots
  have size := p.size
  have budget := p.budget
  have k : z.v ≤ z.ins.length := visible_le _ _
  by_cases b : z.b.length=0
  · rw [b] at prod; simp only [Nat.pow_zero,Nat.mul_one] at prod;omega
  have le : z.a.length≤1 := by omega
  by_cases a : z.a.length=0
  · have empty : z.a=[] := List.eq_nil_of_length_eq_zero a
    have all : ∀ t∈z.ins, z.E t := by
      intro t ht
      apply z.quiet
      apply Classical.byContradiction
      intro h
      obtain ⟨e,q,_⟩ := via_helper p le ht h
      simp [empty] at q
    have zero : z.v = 0 := none_visible all
    have casesB : z.b.length=1 ∨ z.b.length=2 := by omega
    rcases casesB with e|e <;> rw [e] at prod <;> omega
  have hit : ∃ t∈z.ins, z.B t := by
    apply Classical.byContradiction
    intro bad
    have use : ∀ t∈z.ins, ∃ e∈z.a, e≠0 ∧ (t ^^^ e)∈z.ins :=
      fun t h => via_helper p le h (fun u => bad ⟨t,h,u⟩)
    obtain ⟨e,q,ne,_⟩ := use p.x ((p.support _).mpr (by simp))
    apply odd_three p.xy p.yw p.wx (e:=e) ne
    intro t ht
    obtain ⟨d,hd,_,q'⟩ := use t ((p.support _).mpr ht)
    rw [unique le hd q] at q'
    exact (p.support _).mp q'
  obtain ⟨t,ht,g⟩ := hit
  have loss : z.v + z.ins.count t ≤ z.ins.length := hide (z.quiet g)
  rw [p.twice t ht] at loss
  have bb : z.b.length=1 := by omega
  rw [bb] at prod
  omega

end Zone
end Signal
#print axioms Signal.Zone.three_collision
