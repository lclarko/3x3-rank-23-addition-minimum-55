module
public import Mission53.QCaps
/-!
Check strict block inequalities in the quotient. A block substitution vanishing
on the four generators incurs weight zero on the whole removed space.
-/
@[expose] public section
namespace Mission53.RR.Q321
open AddLB

theorem combine_xor (F : Nat → Nat) (a b n : Nat) :
    combine F (a ^^^ b) n = combine F a n ^^^ combine F b n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,combine_bit,combine_bit,combine_bit,← parity_split]
  apply xsum_congr
  intro i _
  rw [Nat.testBit_xor]
  cases (F i).testBit j <;> simp

def Vanishes (F : Nat → Nat) := ∀ a ∈ pivot, combine F a 9 = 0

private theorem red_invariant {F : Nat → Nat} (h : Vanishes F) (x : Nat) :
    combine F (red x) 9 = combine F x 9 := by
  have on (b : Bool) (z : Nat) (hz : z ∈ pivot) :
      combine F (if b then z else 0) 9 = 0 := by
    cases b
    · simp [combine]
    · exact h z hz
  unfold red
  rw [combine_xor,combine_xor,combine_xor,combine_xor,
    on _ 1 (by decide),on _ 10 (by decide),on _ 160 (by decide),on _ 306 (by decide)]
  simp

def volume (F : Nat → Nat) (L : List Nat) :=
  (L.map (fun x => (smallImages (combine F x 9)).length)).prod

private theorem vol_proj {F : Nat → Nat} (h : Vanishes F) (L : List Nat) :
    volume F (proj L) = volume F L := by
  have pa : ∀ x xs, proj (x::xs) = if red x != 0 then red x :: proj xs else proj xs := by
    intro x xs
    simp [proj,List.filter_cons]
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have cons (a : Nat) (ys : List Nat) : volume F (a::ys) =
        (smallImages (combine F a 9)).length * volume F ys := rfl
    rw [pa,cons]
    by_cases hz : red x = 0
    · have zero : combine F x 9 = 0 := by
        rw [← red_invariant h x,hz]
        simp [combine]
      rw [zero,show (smallImages 0).length = 1 by decide]
      simp [hz,ih]
    · rw [ite_eq_left (by simp [hz]),cons,red_invariant h,ih]

theorem enough {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    {M : List Nat} (hp : (raw u).Perm M)
    {F : Nat → Nat} (full : Full F) (zero : Vanishes F) : 2^27 ≤ volume F M := by
  have a := block_bound hd full
  rw [load_prod] at a
  have b : 2^27 ≤ volume F (raw u) := by
    rw [raw,vol_proj zero]
    exact a
  unfold volume at b ⊢
  rw [← prod_perm (hp.map (fun x => (smallImages (combine F x 9)).length))]
  exact b

def pass (L : List Nat) (z : Nat) : Bool :=
  invOK (block9 z) (inverse9 z) &&
    pivot.all (fun x => sum9 (block9 z) x == 0) &&
    decide ((L.map (fun x => card (sum9 (block9 z) x))).prod < 2^27)

theorem ban {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    {M : List Nat} (hp : (raw u).Perm M) {z : Nat} (ok : pass M z = true) : False := by
  simp only [pass,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,
    sum9_eq,cards_exact _ (weightSmall _ _ _)] at ok
  obtain ⟨⟨inv,zero⟩,lt⟩ := ok
  exact Nat.not_lt_of_ge (enough hd hp (inv_full inv) zero) lt

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.enough
#print axioms Mission53.RR.Q321.ban
