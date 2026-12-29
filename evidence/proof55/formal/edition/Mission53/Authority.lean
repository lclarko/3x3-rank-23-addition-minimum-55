module
public import Mission53.Dual
public import Mission53.Lift
public import Mission53.Points
/-!
The numerical input is only the list of individual all-length statements.
The independent tensor rank theorem is unnecessary for this implication.
-/
@[expose] public section
namespace Mission53

theorem rank_of_fact (S : List Nat) (hS : ∀ z ∈ S, z < 512) {r : Nat}
    (h : Fact (spanWords S) r) : QuotientBound (spanWords S) r :=
  quotient_of_fact (span_has_zero S) (fun _ hx => dual_complete S hS hx) h

end Mission53
