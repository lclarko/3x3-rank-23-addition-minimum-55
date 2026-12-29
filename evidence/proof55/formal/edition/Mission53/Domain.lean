module
public import Mission53.Frames
public import Mission53.Profile
public import Mission53.Slices
public import Mission53.Wires
public import Mission53.Slots
public import Mission53.Split
/-! Matching a complete multiset after a change of frame. -/
@[expose] public section
namespace Mission53
open AddLB

def spanWords (basis : List Nat) : List Nat :=
  (List.range (2 ^ basis.length)).map (fun m => combine (fun j => basis.getD j 0) m basis.length)

/-- The transformation is applied after the original ordinary cost test. -/
def Matches (u target : Leg) : Prop :=
  ∃ x : Leg, Reframe u x ∧ (words x).Perm (words target)

theorem no_match {u target : Leg} (real : ActiveLeg u)
    (h : Matches u target) (bad : Strict target) : False := by
  obtain ⟨x,hx,hp⟩ := h
  obtain ⟨v,w,hd,_⟩ := hx.active real
  exact strict_excludes hd (strict_permute hp bad)

end Mission53
