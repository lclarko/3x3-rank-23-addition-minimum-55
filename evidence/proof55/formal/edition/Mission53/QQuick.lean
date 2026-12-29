module
public import Mission53.QScalarData
/-!
A proved row-wise evaluator for scalar certificates. Use the small 3-bit
lanes directly, with an equality to the entrywise matrix operation.
-/
@[expose] public section
namespace Mission53.RR.Q321.Quick
open AddLB Four
set_option maxHeartbeats 8000000

def part (q x i : Nat) :=
  takeBit q (3*i) (x%8) ^^^ takeBit q (3*i+1) ((x>>>3)%8) ^^^
    takeBit q (3*i+2) ((x>>>6)%8)

def product (q x : Nat) := part q x 0 ||| (part q x 1 <<< 3) ||| (part q x 2 <<< 6)

private theorem read_part (q x i j : Nat) :
    (part q x i).testBit j = (decide (j<3) &&
      xsum (fun k => q.testBit (3*i+k) && x.testBit (3*k+j)) 3) := by
  have expand (m b : Nat) :
      (takeBit q m b).testBit j = (q.testBit m && b.testBit j) := by
    rw [takeBit_eq]
    cases q.testBit m <;> simp
  simp only [part,Nat.testBit_xor,expand,show 8=2^3 by rfl,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,xsum,Bool.false_xor]
  by_cases lt : j < 3 <;> simp [lt, Nat.add_comm]

theorem exact_product (q x : Nat) : product q x = mul q x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 9
  · have one : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rw [mul_bit _ _ h]
    rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [-Nat.testBit_zero,product,Nat.testBit_or,Nat.testBit_shiftLeft,read_part]
  · have a : ¬ j-6 < 3 := by omega
    have b : ¬ j-3 < 3 := by omega
    have c : ¬ j < 3 := by omega
    have low : mul q x < 2^j := Nat.lt_of_lt_of_le (mul_bound q x) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ j))
    rw [Nat.testBit_lt_two_pow low]
    simp [product,Nat.testBit_or,Nat.testBit_shiftLeft,read_part,a,b,c]

end Mission53.RR.Q321.Quick
#print axioms Mission53.RR.Q321.Quick.exact_product
