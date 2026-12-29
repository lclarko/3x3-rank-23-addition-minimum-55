import Doubles
import Triangle

/-! No gate normalization or ordering assumptions on the computed targets.
The subspace and the low-codimension visibility condition are parameters. -/
namespace Signal
open AddLB Classical

theorem partition (A : Words) (s : List Nat) :
    ∃ x y : List Nat, x.length+y.length = s.length ∧
      ∀ a∈s, (A a → a∈x) ∧ (¬A a → a∈y) := by
  induction s with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a t ih =>
    obtain ⟨x,y,n,m⟩ := ih
    by_cases h : A a
    · refine ⟨a::x,y,by simp;omega,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|p
      · exact ⟨fun _ => List.mem_cons_self,fun no => (no h).elim⟩
      · exact ⟨fun i => List.mem_cons_of_mem a ((m _ p).1 i),(m _ p).2⟩
    · refine ⟨x,a::y,by simp;omega,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|p
      · exact ⟨fun i => (h i).elim,fun _ => List.mem_cons_self⟩
      · exact ⟨(m _ p).1,fun i => List.mem_cons_of_mem a ((m _ p).2 i)⟩

theorem budget {n : Nat} {P : SLP} {targets : List Nat}
    (nd : targets.Nodup) (has : ∀ x∈targets, IsVal n P x) :
    ∃ extra : List Nat, targets.length+extra.length ≤ n+P.length ∧
      ∀ y, IsVal n P y → y∈targets ∨ y∈extra := by
  let tape := (List.range (n+P.length)).map (val n P)
  have mem : ∀ y, IsVal n P y → y∈tape := by
    rintro y ⟨i,h,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
  obtain ⟨x,y,k,p⟩ := partition (fun a => a∈targets) tape
  have sub : targets ⊆ x := fun t h => (p _ (mem t (has t h))).1 h
  have lim := nd.length_le_of_subset sub
  have size : tape.length = n+P.length := by simp [tape]
  exact ⟨y,by omega, fun z h => or_iff_not_imp_left.mpr ((p z (mem z h)).2)⟩

def Many (I : List Nat) (k : Nat) :=
  ∃ xs : List Nat, xs.Nodup ∧ xs ⊆ I ∧ k ≤ xs.length

/-- The inside and outside lists of a marked space. Words are in the
    original presentation. Only the exterior list must be repetition-free. -/
structure Face where
  D : Words
  linear : Linear D
  points : List Nat
  nd : points.Nodup
  low : ∀ x∈points, x<512
  mem : ∀ x, x∈points ↔ D x
  ins : List Nat
  out : List Nat
  slots : ins.length+out.length=23
  exterior : out.Nodup
  inside : ∀ x∈ins, D x
  outside : ∀ x∈out, ¬ D x
  generate : ∀ x, D x → Span (fun y => y∈ins) x
  dense : Dense (ins++out)

namespace Face
variable (s : Face) {P : SLP}

def onTape (P : SLP) : Prop := Computes 9 P (fun x => x∈(s.ins++s.out))
def hit : Prop := Clash s.D (fun x => x∈s.out)

theorem zone {k : Nat} (ok : s.onTape P) (cheap : P.length ≤ 13)
    (many : Many s.ins k) :
    ∃ z : Zone, z.ins=s.ins ∧ z.out=s.out ∧ z.D=s.D ∧ z.points=s.points ∧
      z.a.length+z.b.length+k+s.out.length ≤ 22 := by
  obtain ⟨xs,nod,sub,size⟩ := many
  have i : ∀ y∈s.ins, InW (IsVal 9 P) s.D y :=
    fun y h => ⟨ok.2 y (List.mem_append.mpr (.inl h)),s.inside y h⟩
  have o : ∀ y∈s.out, OutW (IsVal 9 P) s.D y :=
    fun y h => ⟨ok.2 y (List.mem_append.mpr (.inr h)),s.outside y h⟩
  have nd : (xs++s.out).Nodup := by
    refine List.nodup_append.mpr ⟨nod,s.exterior,?_⟩
    intro x hx y hy eq
    subst y
    exact s.outside _ hy (s.inside _ (sub hx))
  obtain ⟨left,count,leftover⟩ := budget (n:=9) (P:=P) nd (by
    intro y h
    rcases List.mem_append.mp h with g|g
    · exact (i _ (sub g)).1
    · exact (o _ g).1)
  obtain ⟨a,b,l,m⟩ := partition s.D left
  have in_all : ∀ x, InW (IsVal 9 P) s.D x → x∈s.ins ∨ x∈a := by
    intro x hx
    rcases leftover x hx.1 with u|u
    · rcases List.mem_append.mp u with v|v
      · exact .inl (sub v)
      · exact (s.outside _ v hx.2).elim
    · exact .inr ((m _ u).1 hx.2)
  have out_all : ∀ x, OutW (IsVal 9 P) s.D x → x∈s.out ∨ x∈b := by
    intro x hx
    rcases leftover x hx.1 with u|u
    · rcases List.mem_append.mp u with v|v
      · exact (hx.2 (s.inside _ (sub v))).elim
      · exact .inl v
    · exact .inr ((m _ u).2 hx.2)
  have span : ∀ x, s.D x → Span (InW (IsVal 9 P) s.D) x := by
    intro x hx T lin t
    exact s.generate x hx T lin (fun y p => t y (i _ p))
  let z : Zone := ⟨P,ok.1,s.D,s.linear,s.points,s.nd,s.low,s.mem,span,
    s.ins,s.out,a,b,i,o,in_all,out_all,s.dense⟩
  refine ⟨z,rfl,rfl,rfl,rfl,?_⟩
  change a.length+b.length+k+s.out.length ≤ 22
  rw [List.length_append] at count
  omega

def Shape : Prop :=
  (s.points.length=2 ∧ s.ins.length=2 ∧ Many s.ins 1) ∨
  (s.points.length=4 ∧ s.ins.length=4 ∧
    (Many s.ins 3 ∨ (Many s.ins 2 ∧ ∀x∈s.ins, 2 ≤ s.ins.count x))) ∨
  (s.points.length=8 ∧ s.ins.length=6 ∧ Many s.ins 4)

/-- All choices of a doubled point, saturated plane or saturated
    three-space with the indicated number of distinct internal targets. -/
theorem collision (ok : s.onTape P) (cheap : P.length ≤ 13) (good : s.Shape) : s.hit := by
  have slots := s.slots
  have work : ∀ {k : Nat}, Many s.ins k →
      (∀ z : Zone, z.ins=s.ins → z.points=s.points →
       z.a.length+z.b.length+k+s.out.length≤22 → z.Small) → s.hit := by
    intro k many finish
    obtain ⟨z,zi,zo,zd,zp,limit⟩ := s.zone ok cheap many
    have clash := z.small_collision (finish z zi zp limit)
    unfold Zone.clash at clash
    rw [zd,zo] at clash
    exact clash
  rcases good with ⟨d,m,g⟩|⟨d,m,g|⟨g,t⟩⟩|⟨d,m,g⟩
  · exact work g (fun _ i p _ => .inl ⟨by rw [p];exact d,by rw [i];exact m,by omega⟩)
  · exact work g (fun _ i p _ => .inr (.inl ⟨by rw [p];exact d,by rw [i];exact m,.inl (by omega)⟩))
  · apply work g
    intro z a b l
    refine .inr (.inl ⟨by rw [b];exact d,by rw [a];exact m,?_⟩)
    by_cases none : z.b.length=0
    · exact .inl none
    · exact .inr ⟨List.eq_nil_of_length_eq_zero (by omega),by omega,by rw [a];exact t⟩
  · apply work g
    intro z a b l
    refine .inr (.inr ⟨by rw [b];exact d,by rw [a];exact m,?_⟩)
    by_cases none : z.b.length=0
    · exact .inl none
    · exact .inr ⟨List.eq_nil_of_length_eq_zero (by omega),by omega⟩

theorem three_doubles (ok : s.onTape P) (cheap : P.length ≤ 13)
    (d : s.points.length=8) (l : s.ins.length=6)
    {x y w : Nat} (xy : x≠y) (yw : y≠w) (wx : w≠x)
    (support : ∀ t, t∈s.ins ↔ t=x ∨ t=y ∨ t=w)
    (twice : ∀ t∈s.ins, s.ins.count t = 2)
    (free : ∀ u∈s.ins, ∀ v∈s.ins, (u ^^^ v) ∉ s.ins) : s.hit := by
  have many : Many s.ins 3 := by
    refine ⟨[x,y,w],by simp [xy,Ne.symm wx,yw],?_,by simp⟩
    intro t ht
    exact (support t).mpr (by simpa using ht)
  obtain ⟨z,zi,zo,zd,zp,limit⟩ := s.zone ok cheap many
  have slots := s.slots
  have small : z.a.length+z.b.length≤2 := by omega
  have g : Zone.Three z := ⟨by rw [zp];exact d,by rw [zi];exact l,x,y,w,xy,yw,wx,
    by rw [zi];exact support,by rw [zi];exact twice,by rw [zi];exact free,small⟩
  have clash := Zone.three_collision g
  unfold Zone.clash at clash
  rw [zd,zo] at clash
  exact clash
end Face

theorem must_repeat {T : List Nat} {P : SLP} (l : T.length=23)
    (ok : Computes 9 P (fun x => x∈T)) (cheap : P.length ≤ 13) : ¬ T.Nodup := by
  intro t
  obtain ⟨_,m,_⟩ := budget (P:=P) (n:=9) t ok.2
  omega

/-- A triple and twenty distinct other targets that are different modulo x.
    The resulting triangle has sum zero before quotienting. -/
theorem triple_start {P : SLP} {x : Nat} {A : List Nat}
    (ok : Computes 9 P (fun y => y∈(x::x::x::A))) (cheap : P.length ≤ 13)
    (size : A.length=20) (distinct : (0::A).Nodup)
    (apart : ∀ a∈(0::A), ∀ b∈(0::A), (a ^^^ b)≠x) :
    Triangle A := by
  have av : ∀ y∈A, IsVal 9 P y := fun y h => ok.2 y (by simp [h])
  have notx : x∉A := by
    intro hx
    exact apart x (by simp [hx]) 0 (by simp) (Nat.xor_zero x)
  have nd : (x::A).Nodup := List.nodup_cons.mpr ⟨notx,(List.nodup_cons.mp distinct).2⟩
  obtain ⟨l,k,extra⟩ := budget (P:=P) (n:=9) nd (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|p
    · exact ok.2 _ (by simp)
    · exact av _ p)
  rw [List.length_cons] at k
  have span : ∃ e : Nat, ∀ t∈l, t=e := by
    cases l with
    | nil => exact ⟨0,by simp⟩
    | cons e v =>
      have single : (e::v).length≤1 := by omega
      exact ⟨e,fun t h => unique single h List.mem_cons_self⟩
  obtain ⟨e,belongs⟩ := span
  apply triangle_at_twenty x e ok.1 av _ distinct apart size
  intro t h
  rcases extra _ h with p|p
  · rcases List.mem_cons.mp p with u|u
    · exact .inl (one_sum (by simp [u]))
    · exact .inr u
  · exact .inl (one_sum (by simp [belongs t p]))

end Signal
#print axioms Signal.must_repeat
#print axioms Signal.triple_start

#print axioms Signal.Face.collision
#print axioms Signal.Face.three_doubles
