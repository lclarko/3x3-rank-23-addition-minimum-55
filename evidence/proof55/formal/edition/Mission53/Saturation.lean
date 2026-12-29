module
public import Mission53.Collision
/-! Saturation and a one-spare variant for a distinguished slot.
The argument counts binary responses. It needs no matrix rank axioms. -/
@[expose] public section
namespace Mission53.Four
open AddLB

theorem eq_xor {a b : Nat} (z : a ^^^ b = 0) : a = b := by
  have h := congrArg (fun x => x ^^^ b) z
  simpa [Nat.xor_assoc,Nat.xor_self] using h

def Separate (q h : Nat) :=
  ∀ x, x < 2^h → ∀ y, y < 2^h → mul q x = mul q y → x = y

theorem left_separate {q h r : Nat}
    (he : ∀ x, x < 2^h → mul r (mul q x) = x) : Separate q h := by
  intro x hx y hy eq
  exact (he _ hx).symm.trans ((congrArg (mul r) eq).trans (he _ hy))

/-- A tight evaluation gives a preimage with the marked bit set. -/
theorem preimage {u v w : Leg} (hd : IsDecomp u v w) {p q h : Nat}
    (hp : p ∈ hits u q) (hh : (hits u q).length = h) (sep : Separate q h) :
    ∃ x, x < 2^h ∧ mul q x = reflect (ofFin w p) ∧ dot x (ofFin v p) = true := by
  have sm : ((hits u q).erase p).length < h := by
    have pos := List.length_pos_of_mem hp
    rw [List.length_erase_of_mem hp]
    omega
  obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ (fun x => x) sm
  have drop := dropped hd hp (a ^^^ b) eq
  cases h0 : dot (a ^^^ b) (ofFin v p) with
  | false =>
    rw [h0, ite_eq_right (by decide : ¬ false = true), mul_add] at drop
    exact False.elim (ne (sep _ ha _ hb (eq_xor drop)))
  | true =>
    rw [h0, ite_eq_left rfl] at drop
    exact ⟨a ^^^ b,Nat.xor_lt_two_pow ha hb,drop,h0⟩

/-- A kernel vector cannot change even one of the tight evaluation bits, since
one could otherwise always force that bit to zero without affecting any output. -/
theorem silent {u v w : Leg} (hd : IsDecomp u v w) {p q h : Nat}
    (hp : p ∈ hits u q) (hh : (hits u q).length = h) (sep : Separate q h)
    {z : Nat} (kz : mul q z = 0) : dot z (ofFin v p) = false := by
  cases bit : dot z (ofFin v p) with
  | false => rfl
  | true =>
    let f (x : Nat) := if dot x (ofFin v p) then x ^^^ z else x
    have pass (x : Nat) : mul q (f x) = mul q x := by
      unfold f
      split
      · rw [mul_add,kz,Nat.xor_zero]
      · rfl
    have off (x : Nat) : dot (f x) (ofFin v p) = false := by
      unfold f
      cases hx : dot x (ofFin v p) <;> simp [read_add,hx,bit]
    have sm : ((hits u q).erase p).length < h := by
      have pos := List.length_pos_of_mem hp
      rw [List.length_erase_of_mem hp]
      omega
    obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ f sm
    have drop := dropped hd hp _ eq
    rw [read_add,off,off,mul_add,pass,pass] at drop
    exact False.elim (ne (sep _ ha _ hb (eq_xor drop)))

theorem required {u v w : Leg} (hd : IsDecomp u v w) {p q h : Nat}
    (hp : p ∈ hits u q) (hh : (hits u q).length = h) (sep : Separate q h)
    {z : Nat} (hz : mul q z = reflect (ofFin w p)) : dot z (ofFin v p) = true := by
  obtain ⟨x,_,hx,b⟩ := preimage hd hp hh sep
  have k : mul q (x ^^^ z) = 0 := by rw [mul_add,hx,hz,Nat.xor_self]
  have f := silent hd hp hh sep k
  rw [read_add,b] at f
  cases h0 : dot z (ofFin v p) <;> simp [h0] at f ⊢

/-- At rank six with seven hits, a marked bit seeing the kernel forces its
output word into the image. Use 128 inputs indexed by a six-bit section and
a switch that toggles the marked bit. The other six bits must collide. -/
theorem one_spare {u v w : Leg} (hd : IsDecomp u v w) {p q : Nat}
    (hp : p ∈ hits u q) (hh : (hits u q).length = 7) (sep : Separate q 6)
    {z : Nat} (small : z < 512) (kz : mul q z = 0) (on : dot z (ofFin v p) = true) :
    ∃ x, x < 512 ∧ mul q x = reflect (ofFin w p) := by
  let f (x : Nat) := if x < 64 then x%64 else x%64 ^^^ z
  have pass (x : Nat) : mul q (f x) = mul q (x%64) := by
    unfold f
    split
    · rfl
    · rw [mul_add,kz,Nat.xor_zero]
  have bound (x : Nat) : f x < 2^9 := by
    unfold f
    split
    · omega
    · exact Nat.xor_lt_two_pow (n:=9) (by omega) small
  have sm : ((hits u q).erase p).length < 7 := by
    rw [List.length_erase_of_mem hp,hh]
    decide
  obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ f sm
  have drop := dropped hd hp _ eq
  cases h0 : dot (f a ^^^ f b) (ofFin v p) with
  | true =>
    rw [h0,ite_eq_left rfl] at drop
    exact ⟨_,Nat.xor_lt_two_pow (bound a) (bound b),drop⟩
  | false =>
    rw [h0,ite_eq_right (by decide : ¬ false = true),mul_add,pass,pass] at drop
    have he := sep _ (by omega) _ (by omega) (eq_xor drop)
    rw [read_add] at h0
    unfold f at h0
    by_cases x : a < 64
    · by_cases y : b < 64
      · omega
      · simp [x,y,he,read_add,on] at h0
    · by_cases y : b < 64
      · simp [x,y,he,read_add,on] at h0
      · omega

end Mission53.Four
#print axioms Mission53.Four.one_spare
