module
public import Mission53.Strip
public import Mission53.Outside
public import Mission53.Schedule
public import Mission53.Transfer
/-! The extra tests used for the active capacities. -/
@[expose] public section
namespace Mission53
open AddLB

def sharpen (b : BoundRow) : Bool :=
  [28,88,91,92,248,249,410].contains b.index

def basicCap (b : BoundRow) : Nat :=
  if b.index = 18 then 12 else if sharpen b then 22 - b.lower else 23 - b.lower

def dataTest (b : BoundRow) : Bool :=
  (if b.index = 18 then (spanWords b.basis).all (fun a => decide (a < 64)) else true) &&
  (if sharpen b then decide (13 ≤ b.lower) &&
     (List.range 3).all (fun j => (spanWords b.basis).contains (2^j)) else true)

end Mission53
