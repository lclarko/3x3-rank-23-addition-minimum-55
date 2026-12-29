module
public import Mission53.QTransfer
public import Mission53.QCoverage
public import Mission53.QOperators
public import Mission53.QAll
/-!
Discharge the original value 18 at 321 from earlier claims. The proof
checks projection, capacity, finite enumeration and both terminal tests.
The earlier numerical facts themselves remain explicit premises.
-/
@[expose] public section
namespace Mission53.RR.Q321
open AddLB Reduction

theorem residual_link : withheld = residual := by rfl

theorem at321 (earlier : Earlier) : Claim 321 := by
  intro n u v w hd
  change (row 321).lower ≤ outsideCount (space 321) u
  rw [literal.2]
  by_cases hi : 18 ≤ outsideCount (space 321) u
  · exact hi
  have h := forced earlier hd (Nat.lt_of_not_ge hi)
  obtain ⟨M,hm,perm⟩ := cover h
  have member := surviving hd perm hm
  rw [residual_link] at member
  have actual : ScalarOK M := scalar_ok hd (read_hits hd M perm) (read_slots hd M perm)
  exact False.elim (Quick.reject_all M member actual)

theorem input167 (h : Used167) : Inputs := complete at321 h

end Mission53.RR.Q321
#check Mission53.RR.Q321.at321
#print axioms Mission53.RR.Q321.at321
#print axioms Mission53.RR.Q321.input167
