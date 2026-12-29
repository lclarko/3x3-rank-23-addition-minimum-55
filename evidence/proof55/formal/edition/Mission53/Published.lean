module
public import Mission53.Authority
public import Mission53.Derived
public import Mission53.Fast
/-! Decoding the literal certificates for the block inequality. -/
@[expose] public section
namespace Mission53
open AddLB

def tagOK (n : Nat) := valid (n >>> 32)
def payload (n : Nat) : Leg := resolve (n >>> 32)

theorem tag_strict {n : Nat} (h : tagOK n = true) : Strict (payload n) := valid_strict h

def Checked (records : List (List Nat)) : Prop := records.all (fun l => l.all tagOK) = true

def InPacket (records : List (List Nat)) (x : Leg) : Prop :=
  ∃ z ∈ records.flatten, payload z = x

theorem packed_strict {records : List (List Nat)} (h : Checked records)
    {x : Leg} (hx : InPacket records x) : Strict x := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨l,hl,hz0⟩ := List.mem_flatten.mp hz
  exact tag_strict (List.all_eq_true.mp (List.all_eq_true.mp h l hl) z hz0)

end Mission53
