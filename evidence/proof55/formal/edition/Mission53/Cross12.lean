module
public import Mission53.Original
/-!
The exceptional six-double shape in the original-table census. Twelve
cross slots with six on each off-center arm and no center cannot supply
the corner coefficient. Only the original square bound (class 87) is used.
-/
@[expose] public section
namespace Mission53.RR
open AddLB

def cross : List Nat := spanWords [1,2,4,8,64]

def Arm (x : Nat) : Prop := 2 ≤ x ∧ x < 8
instance (x : Nat) : Decidable (Arm x) := inferInstanceAs (Decidable (2 ≤ x ∧ x < 8))

def rset (u : Leg) := (List.finRange 23).filter (fun i => decide (Arm (u i)))

def tr (u : Leg) : Leg := fun i => reflect (u i)

/-- A directly testable obstruction on a single list. The rotated version
is included explicitly, so there is no reliance on a software symmetry. -/
structure SixSix (u : Leg) : Prop where
  full : occupancy cross u = 12
  reflected : occupancy cross (tr u) = 12
  r : (rset u).length ≤ 6
  c : (rset (tr u)).length ≤ 6
  all : ∀ i, u i ∈ cross → Arm (u i) ∨ Arm (reflect (u i))

theorem cross_rank (inputs : Inputs) : QuotientBound cross 11 :=
  ranks inputs ⟨87,[1,2,4,8,64],11,12⟩ (List.mem_of_getElem? (i:=87) rfl)

theorem outside_silent (inputs : Inputs) {u v w : Leg} (hd : IsDecomp u v w)
    (full : occupancy cross u = 12) {p : Fin 23} (outside : u p ∉ cross)
    {j : Nat} (hj : j < 3) : (w p).testBit (3*j) = false := by
  have h : HasRow cross := by unfold HasRow; decide +kernel
  cases e : (w p).testBit (3*j) with
  | false => rfl
  | true =>
    have no := out_or_drop h (cross_rank inputs) hd outside hj e
    omega

theorem arm_read {u v w : Leg} (hd : IsDecomp u v w) (y : Nat)
    {a k : Nat} (ha : a < 3) (hk : k < 3) :
    xsum (fun t => dot y (ofFin v t) && (ofFin w t).testBit (3*k) &&
      (ofFin u t).testBit a) 23 = y.testBit (3*a+k) := by
  rw [slice_eq (isDecomp_cyc hd) y _ _ (by omega) (by omega)]
  have step : ∀ b, b < 9 →
      (y.testBit b && tT b (3*k) a) = if b = 3*a+k then y.testBit b else false := by
    intro b hb
    have h := coord_cyclic hb ha hk (show 0<3 by decide) (show 0<3 by decide)
    simp only [Nat.add_zero, Nat.zero_add,Nat.mul_zero,and_true] at h
    rw [h]
    by_cases e : b = 3*a+k <;> simp [e]
  unfold slice
  rw [xsum_congr step]
  exact parity_at (i:=3*a+k) (by omega) (fun b => y.testBit b)

theorem orthogonal {x : Nat} (h : Arm (reflect x))
    {a : Nat} (h0 : 1 ≤ a) (ha : a < 3) : x.testBit a = false := by
  have small := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (n:=2) (by decide)
      (show 3 ≤ 3*a by omega)))
  unfold reflect at small
  have e : (3*a)%3=0 := by omega
  have f : (3*a)/3=a := by omega
  rw [bit_pack (by omega),e,f] at small
  simpa using small

theorem determined (inputs : Inputs) {u v w : Leg} (hd : IsDecomp u v w)
    (full : occupancy cross u = 12)
    (inside : ∀ i, u i ∈ cross → Arm (u i) ∨ Arm (reflect (u i)))
    {x y : Nat} (h : ∀ i ∈ rset u, dot x (v i) = dot y (v i))
    (b : Nat) (hb : 3 ≤ b) (ht : b < 9) : x.testBit b = y.testBit b := by
  have a : 1 ≤ b/3 := by omega
  have a' : b/3 < 3 := by omega
  have k : b%3 < 3 := by omega
  have e := (arm_read hd x a' k).symm
  rw [Nat.div_add_mod] at e
  have f := (arm_read hd y a' k).symm
  rw [Nat.div_add_mod] at f
  rw [e,f]
  apply xsum_congr
  intro j hj
  simp only [ofFin_lt _ hj]
  let i : Fin 23 := ⟨j,hj⟩
  by_cases yes : u i ∈ cross
  · rcases inside i yes with r|c
    · rw [h _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true r⟩)]
    · rw [orthogonal c a a']
      simp
  · rw [outside_silent inputs hd full yes k]
    simp

/-- A basis of the six relevant B coordinates plus its first coordinate. -/
def seven (x : Nat) : Nat := (x%2) + 8*(x/2)

theorem seven_bits : ∀ x, x < 128 →
    (seven x).testBit 0 = x.testBit 0 ∧ (seven x).testBit 1 = false ∧
    (seven x).testBit 2 = false ∧
    ∀ j, j < 7 → 0 < j → (seven x).testBit (2+j) = x.testBit j := by decide +kernel


/-- If one of the six V forms saw the corner coordinate, they would read
seven independent B bits. This is impossible for six binary values. -/
theorem row_silent (inputs : Inputs) {u v w : Leg} (hd : IsDecomp u v w)
    (full : occupancy cross u = 12) (few : (rset u).length ≤ 6)
    (inside : ∀ i, u i ∈ cross → Arm (u i) ∨ Arm (reflect (u i)))
    {p : Fin 23} (hp : Arm (u p)) : (v p).testBit 0 = false := by
  cases hit : (v p).testBit 0 with
  | false => rfl
  | true =>
    let J := rset u
    let f (x i : Nat) := (dot (seven x) (v (J.getD i 0))).toNat
    have hh : 2^7 ≤ imageProduct (fun _ => [0,1]) J.length := by
      apply bounded_maps _ f
      · intro x _ j _
        unfold f
        cases dot (seven x) (v (J.getD j 0)) <;> simp
      intro x hx y hy e
      have same : ∀ i ∈ J, dot (seven x) (v i) = dot (seven y) (v i) := by
        intro i hi
        obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hi
        have z := e k hk
        simp only [f,List.getD,List.getElem?_eq_getElem hk,eq,Option.getD] at z
        cases a : dot (seven x) (v i) <;> cases b : dot (seven y) (v i) <;> simp [a,b] at z ⊢
      have agree := determined inputs hd full inside same
      obtain ⟨a,b,c,d⟩ := seven_bits x hx
      obtain ⟨a',b',c',d'⟩ := seven_bits y hy
      have h0 := same p (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hp⟩)
      unfold dot at h0
      have tail : ∀ j, j < 9 → j ≠ 0 →
          ((seven x).testBit j && (v p).testBit j) =
          ((seven y).testBit j && (v p).testBit j) := by
        intro j hj ne
        by_cases h : 3 ≤ j
        · rw [agree _ h hj]
        · have z : j = 1 ∨ j = 2 := by omega
          rcases z with rfl | rfl
          · rw [b,b']
          · rw [c,c']
      have first := isolate (i:=0) (by decide : 0 < 9) _ _ h0 tail
      simp only [a,a',hit,Bool.and_true] at first
      apply bit_bound_ext hx hy
      intro i hi
      by_cases z : i = 0
      · subst i; exact first
      · rw [← d i hi (by omega),← d' i hi (by omega)]
        exact agree _ (by omega) (by omega)
    have hm (n : Nat) : imageProduct (fun _ => [0,1]) n = 2^n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [imageProduct,ih,Nat.pow_succ];rfl
    rw [hm] at hh
    have hn : 7 ≤ (rset u).length := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh
    omega

theorem reflect_cross {x : Nat} (hx : x < 512) :
    reflect x ∈ cross → x ∈ cross := by
  have all : ∀ a ∈ cross, reflect a ∈ cross := by
    have ok : cross.all (fun a => decide (reflect a ∈ cross)) = true := by decide +kernel
    simpa [List.all_eq_true] using ok
  intro h
  have he := all _ h
  rwa [reflect_cancel hx] at he

theorem bad_cross (inputs : Inputs) {u v w : Leg} (hd : IsDecomp u v w) :
    ¬ SixSix u := by
  intro case6
  have rotated : ∀ i, tr u i ∈ cross → Arm (tr u i) ∨ Arm (reflect (tr u i)) := by
    intro i hi
    have h := case6.all i (reflect_cross (hd.1 i).1 hi)
    unfold tr
    rw [reflect_cancel (hd.1 i).1]
    exact h.symm
  have at0 : ∀ t, t < 23 →
      ((ofFin u t).testBit 0 && (ofFin v t).testBit 0 && (ofFin w t).testBit 0) = false := by
    intro t ht
    simp only [ofFin_lt _ ht]
    let s : Fin 23 := ⟨t,ht⟩
    by_cases ok : u s ∈ cross
    · rcases case6.all s ok with r|c
      · have h := row_silent inputs hd case6.full case6.r case6.all r
        simp [h,s] at *
      · have h := row_silent inputs (decomp_reflect hd) case6.reflected case6.c rotated c
        change (reflect (w s)).testBit 0 = false at h
        unfold reflect at h
        rw [bit_pack (by decide : 0<9)] at h
        change (w s).testBit 0 = false at h
        rw [h]
        simp
    · have h := outside_silent inputs hd case6.full ok (j:=0) (by decide)
      change (w s).testBit 0 = false at h
      rw [h]
      simp
  have h0 := hd.2 0 0 0 (by decide) (by decide) (by decide)
  rw [xsum_congr at0,parity_false] at h0
  exact Bool.false_ne_true h0

end Mission53.RR
#print axioms Mission53.RR.bad_cross
