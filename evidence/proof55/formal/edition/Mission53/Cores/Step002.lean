module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step002 : List Rule := [
  ⟨52, [⟨14, 0, 0, false⟩]⟩,
  ⟨53, [⟨14, 0, 0, false⟩]⟩,
  ⟨54, [⟨11, 72, 24, false⟩]⟩,
  ⟨55, [⟨3, 0, 15, false⟩, ⟨7, 76, 8, false⟩, ⟨11, 72, 24, false⟩, ⟨14, 134, 85, false⟩, ⟨14, 7, 3, false⟩]⟩,
  ⟨56, [⟨14, 76, 72, false⟩, ⟨14, 90, 85, false⟩, ⟨14, 0, 0, false⟩, ⟨14, 7, 2, false⟩, ⟨2, 32, 7, false⟩]⟩,
  ⟨58, [⟨16, 32, 80, false⟩]⟩,
  ⟨59, [⟨16, 33, 80, false⟩]⟩,
  ⟨60, [⟨14, 24, 10, false⟩]⟩,
  ⟨61, [⟨14, 24, 10, false⟩]⟩,
  ⟨65, [⟨10, 72, 74, false⟩, ⟨3, 0, 140, false⟩, ⟨10, 8, 8, false⟩, ⟨14, 122, 100, false⟩, ⟨14, 121, 103, false⟩]⟩,
  ⟨66, [⟨10, 72, 75, false⟩]⟩,
  ⟨67, [⟨10, 72, 75, false⟩, ⟨3, 0, 72, false⟩, ⟨13, 40, 41, false⟩, ⟨16, 39, 63, false⟩, ⟨16, 37, 61, false⟩]⟩
]
theorem Step002_ok : Step002.all valid = true := by decide +kernel

end Mission53.RR.Reduction
