module
public import Mission53.Original
/-!
Counting the responses on the hit positions of one evaluation A=Q, B=X.
A hit at p emits reflect (w p) when v p reads one. In a tight evaluation it
must read one on *every* preimage of that value. With one extra hit, seeing
any kernel vector still forces reflect (w p) into the image.
-/
@[expose] public section
namespace Mission53.Four
open AddLB

def mul (q x : Nat) := rowChange (fun i j => q.testBit (3*i+j)) x

theorem mul_bound (q x : Nat) : mul q x < 512 := bsum_lt _ 9

theorem mul_bit (q x : Nat) {k : Nat} (h : k < 9) :
    (mul q x).testBit k = xsum (fun j =>
      q.testBit (3*(k/3)+j) && x.testBit (3*j+k%3)) 3 := by
  unfold mul rowChange
  rw [bit_pack h]

theorem mul_add (q x y : Nat) : mul q (x ^^^ y) = mul q x ^^^ mul q y := by
  apply bit_bound_ext (n:=9) (mul_bound _ _) (Nat.xor_lt_two_pow (mul_bound _ _) (mul_bound _ _))
  intro k h
  rw [Nat.testBit_xor,mul_bit _ _ h,mul_bit _ _ h,mul_bit _ _ h,← parity_split]
  apply xsum_congr
  intro j _
  rw [Nat.testBit_xor]
  cases q.testBit (3*(k/3)+j) <;> simp

theorem read_add (x y v : Nat) : dot (x ^^^ y) v = (dot x v ^^ dot y v) := by
  unfold dot
  rw [← parity_split]
  apply xsum_congr
  intro j _
  rw [Nat.testBit_xor]
  cases v.testBit j <;> simp

theorem mul_read {u v w : Leg} (hd : IsDecomp u v w) (q x : Nat)
    {k : Nat} (hk : k < 9) :
    (mul q x).testBit k = xsum (fun t =>
      dot q (ofFin u t) && dot x (ofFin v t) &&
        (ofFin w t).testBit (3*(k%3)+k/3)) 23 := by
  have hv (b : Nat) (hb : b < 9) :
      slice q b (3*(k%3)+k/3) =
        if b%3=k%3 then q.testBit (3*(k/3)+b/3) else false := by
    unfold slice
    have step (a : Nat) (ha : a < 9) :
        (q.testBit a && tT a b (3*(k%3)+k/3)) =
        if a = 3*(k/3)+b/3 then (if b%3=k%3 then q.testBit a else false) else false := by
      have o := coord_cyclic ha (show k/3<3 by omega) (show b/3<3 by omega)
        (show k%3<3 by omega) (show b%3<3 by omega)
      rw [Nat.div_add_mod] at o
      rw [o]
      by_cases e : a = 3*(k/3)+b/3 <;> by_cases h : b%3=k%3 <;> simp [e,h]
    rw [xsum_congr step]
    exact parity_at (i:=3*(k/3)+b/3) (by omega) (fun a => if b%3=k%3 then q.testBit a else false)
  have expand (t : Nat) (_ : t < 23) :
      (dot q (ofFin u t) && dot x (ofFin v t) && (ofFin w t).testBit (3*(k%3)+k/3)) =
      xsum (fun b => x.testBit b && (dot q (ofFin u t) &&
        (ofFin v t).testBit b && (ofFin w t).testBit (3*(k%3)+k/3))) 9 := by
    unfold dot
    simp only [left_parity,right_parity]
    apply xsum_congr
    intro b _
    simp only [Bool.and_assoc,Bool.and_left_comm]
  rw [xsum_congr expand, parity_swap 23 9]
  have seq (b : Nat) (hb : b < 9) :
      xsum (fun t => x.testBit b && (dot q (ofFin u t) && (ofFin v t).testBit b &&
          (ofFin w t).testBit (3*(k%3)+k/3))) 23 =
        (x.testBit b && (if b%3 = k%3 then q.testBit (3*(k/3)+b/3) else false)) := by
    rw [← left_parity,slice_eq hd q _ _ hb (by omega),hv b hb]
  rw [xsum_congr seq, parity_nine, mul_bit _ _ hk]
  apply xsum_congr
  intro j hj
  symm
  have sub (t : Nat) (ht : t < 3) :
      (x.testBit (3*j+t) && (if (3*j+t)%3=k%3 then
        q.testBit (3*(k/3)+(3*j+t)/3) else false)) =
      if t=k%3 then q.testBit (3*(k/3)+j) && x.testBit (3*j+t) else false := by
    rw [show (3*j+t)%3=t by omega,show (3*j+t)/3=j by omega]
    by_cases e : t=k%3 <;> simp [e,Bool.and_comm]
  rw [xsum_congr sub]
  exact parity_at (i:=k%3) (by omega) (fun t => q.testBit (3*(k/3)+j) && x.testBit (3*j+t))

def hits (u : Leg) (q : Nat) :=
  (List.range 23).filter (fun s => dot q (ofFin u s))

theorem dropped {u v w : Leg} (hd : IsDecomp u v w) {q p : Nat}
    (hp : p ∈ hits u q) (x : Nat)
    (hz : ∀ s ∈ (hits u q).erase p, dot x (ofFin v s) = false) :
    mul q x = if dot x (ofFin v p) then reflect (ofFin w p) else 0 := by
  obtain ⟨hl,hp'⟩ := List.mem_filter.mp hp
  have hlt := List.mem_range.mp hl
  have sm : (if dot x (ofFin v p) then reflect (ofFin w p) else 0) < 2^9 := by
    split
    · exact bsum_lt _ 9
    · decide
  apply bit_bound_ext (n:=9) (mul_bound q x) sm
  intro k hk
  rw [mul_read hd _ _ hk]
  let c := 3*(k%3)+k/3
  have step (s : Nat) (hs : s < 23) :
      (dot q (ofFin u s) && dot x (ofFin v s) && (ofFin w s).testBit c) =
      if s=p then (dot x (ofFin v s) && (ofFin w s).testBit c) else false := by
    by_cases e : s=p
    · subst s;simp [hp']
    cases h : dot q (ofFin u s) with
    | false => simp [e]
    | true =>
      have mem : s ∈ hits u q := List.mem_filter.mpr ⟨List.mem_range.mpr hs,h⟩
      have f := hz _ ((List.mem_erase_of_ne e).mpr mem)
      simp [f,e]
  rw [xsum_congr step, parity_at hlt (fun s => dot x (ofFin v s) && (ofFin w s).testBit c)]
  cases h : dot x (ofFin v p) <;> simp [reflect, bit_pack hk,c]

theorem duplicate_response (v : Leg) (J : List Nat) (E : Nat → Nat)
    {h : Nat} (small : J.length < h) :
    ∃ a, a < 2^h ∧ ∃ b, b < 2^h ∧ a ≠ b ∧
      ∀ s ∈ J, dot (E a ^^^ E b) (ofFin v s) = false := by
  apply Classical.byContradiction
  intro fail
  let f (x k : Nat) := (dot (E x) (ofFin v (J.getD k 0))).toNat
  have h0 : 2^h ≤ imageProduct (fun _ => [0,1]) J.length := by
    apply bounded_maps _ f
    · intro x _ i _
      unfold f
      cases dot (E x) (ofFin v (J.getD i 0)) <;> simp
    intro a ha b hb he
    apply Classical.byContradiction
    intro ne
    apply fail
    refine ⟨a,ha,b,hb,ne,?_⟩
    intro s hs
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hs
    have t := he k hk
    simp only [f,List.getD,List.getElem?_eq_getElem hk,eq,Option.getD] at t
    rw [read_add]
    cases x : dot (E a) (ofFin v s) <;> cases y : dot (E b) (ofFin v s) <;> simp [x,y] at t ⊢
  have val (n : Nat) : imageProduct (fun _ => [0,1]) n = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [imageProduct,ih,Nat.pow_succ]; rfl
  rw [val] at h0
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h0
  omega

end Mission53.Four
