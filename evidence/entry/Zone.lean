import Packing
import Isolated

/-! Translate the dimensions used in the wire proof to cardinalities. The three
inequalities in Dense are hypotheses about the *whole list*, for every
linear space. There is no assumption on a preferred sequence of flags. -/
namespace Signal
open AddLB Classical

noncomputable def visible (X : Words) : List Nat → Nat
  | [] => 0
  | x::xs => if X x then visible X xs else visible X xs + 1

def Covers (X : Words) (reps : List Nat) :=
  ∀ a, a < 512 → ∃ b∈reps, X (a ^^^ b)

def Ceiling (v r : Nat) : Prop :=
  (v≤2 → r≤1) ∧ (v≤5 → r≤2) ∧ (v≤8 → r≤4)

def Dense (words : List Nat) : Prop :=
  ∀ X, Linear X → ∃ reps : List Nat, Covers X reps ∧ Ceiling (visible X words) reps.length

theorem visible_append (X : Words) (a b : List Nat) :
    visible X (a++b) = visible X a + visible X b := by
  induction a with
  | nil => simp [visible]
  | cons y a ih =>
    by_cases h : X y <;> simp [visible,h,ih] <;> omega

theorem visible_le (X : Words) (a : List Nat) : visible X a ≤ a.length := by
  induction a with
  | nil => simp [visible]
  | cons y a ih => by_cases h : X y <;> simp [visible,h] <;> omega

theorem none_visible {X : Words} {a : List Nat} (h : ∀ y∈a, X y) :
    visible X a = 0 := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    have b := h y (by simp)
    simp [visible,b,ih (fun _ k => h _ (List.mem_cons_of_mem y k))]

theorem hide {X : Words} {a : List Nat} {x : Nat} (h : X x) :
    visible X a + a.count x ≤ a.length := by
  induction a with
  | nil => simp [visible]
  | cons y a ih =>
    by_cases eq : y=x
    · subst y; simp [visible,h]; omega
    · by_cases hy : X y <;> simp [visible,hy,eq] <;> omega

theorem spanClosed (A : Words) : Linear (Span A) :=
  ⟨fun _ h _ => h.zero, fun p q T h k => h.add (p T h k) (q T h k)⟩

theorem contained {A : Words} {x : Nat} (h : A x) : Span A x := fun _ _ s => s x h

/-- A particular space on a particular 9-input tape. The two
    extra lists only need to contain all the respective nontarget wires. -/
structure Zone where
  tape : SLP
  wf : WF 9 tape
  D : Words
  linear : Linear D
  points : List Nat
  nd : points.Nodup
  low : ∀ x∈points, x<512
  mem : ∀ x, x∈points ↔ D x
  gen : ∀ x, D x → Span (InW (IsVal 9 tape) D) x
  ins : List Nat
  out : List Nat
  a : List Nat
  b : List Nat
  in_val : ∀ x∈ins, InW (IsVal 9 tape) D x
  out_val : ∀ x∈out, OutW (IsVal 9 tape) D x
  in_all : ∀ x, InW (IsVal 9 tape) D x → x∈ins ∨ x∈a
  out_all : ∀ x, OutW (IsVal 9 tape) D x → x∈out ∨ x∈b
  dense : Dense (ins++out)

namespace Zone
variable (z : Zone)
def clash := Clash z.D (fun x => x∈z.out)
def E := Span (OutW (IsVal 9 z.tape) z.D)
def B := Touch (IsVal 9 z.tape) z.D
noncomputable def v := visible z.E z.ins

theorem quiet {x : Nat} (h : z.B x) : z.E x :=
  ((intersection z.wf z.linear x).mpr (contained h)).2

theorem via {x : Nat} (hx : z.D x) (h : z.E x) : Span z.B x :=
  (intersection z.wf z.linear x).mp ⟨z.gen _ hx,h⟩

theorem range_bound (no : ¬ z.clash) :
    ∃ r : Nat, Ceiling z.v r ∧ z.points.length ≤ r * 2^z.b.length ∧
        (r < z.points.length → ∃ x, z.B x ∧ x≠0) := by
  have lin : Linear z.E := spanClosed _
  obtain ⟨reps,c,h⟩ := z.dense z.E lin
  have silent := none_visible (X:=z.E) (a:=z.out) (fun _ p => contained (z.out_val _ p))
  rw [visible_append,silent,Nat.add_zero] at h
  have box : ∀ L : List Nat, (∀ x, Span z.B x → x∈L) →
        z.points.length ≤ reps.length * L.length := by
    intro L card
    apply packing lin z.nd (fun _ hx => c _ (z.low _ hx))
    intro x hx y hy p
    exact card _ (z.via (z.linear.add ((z.mem x).mp hx) ((z.mem y).mp hy)) p)
  obtain ⟨L,sz,m⟩ := sparse (A:=fun x => x∈z.out) z.linear no z.out_all
  refine ⟨reps.length,h,by rw [←sz]; exact box L m,?_⟩
  intro lt
  apply Classical.byContradiction
  intro empty
  have k := box [0] (by
    intro x p
    apply p _ (closed_sums [])
    intro u t
    by_cases nz : u = 0
    · subst u; exact (closed_sums []).zero
    · exact (empty ⟨_,t,nz⟩).elim)
  simp at k
  omega

/-- A doubled point, a plane at four, or a three-space at six.
    Only the last two can require the one-extra-wire case. -/
def Small : Prop :=
  (z.points.length=2 ∧ z.ins.length=2 ∧ z.b.length=0) ∨
  (z.points.length=4 ∧ z.ins.length=4 ∧
    (z.b.length=0 ∨ (z.a=[] ∧ z.b.length=1 ∧ ∀ x∈z.ins, 2≤z.ins.count x))) ∨
  (z.points.length=8 ∧ z.ins.length=6 ∧ (z.b.length=0 ∨ (z.a=[] ∧ z.b.length=1)))

theorem small_collision (s : z.Small) : z.clash := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,⟨c1,c2,c3⟩,prod,has⟩ := z.range_bound no
  have k : z.v ≤ z.ins.length := visible_le _ _
  unfold Small at s
  have less : r < z.points.length := by omega
  obtain ⟨x,h,_⟩ := has less
  have pos : z.b.length≠0 := by
    intro u
    rw [u] at prod
    simp at prod
    omega
  have inside : z.a = [] := by
    rcases s with f|⟨_,_,q|⟨w,_⟩⟩|⟨_,_,q|⟨w,_⟩⟩ <;> first | assumption | omega
  have member : x∈z.ins := (z.in_all x h.1).resolve_right (by simp [inside])
  have loss : z.v + z.ins.count x ≤ z.ins.length := hide (z.quiet h)
  have drop : 0<z.ins.count x := List.count_pos_iff.mpr member
  have one : z.b.length=1 := by omega
  rw [one] at prod
  rcases s with f|⟨m,l,q|⟨_,_,two⟩⟩|f
  · omega
  · omega
  · have := two x member; omega
  · omega
end Zone
end Signal
#print axioms Signal.Zone.small_collision
