module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step000 : List Rule := [
  ⟨0, []⟩,
  ⟨6, [⟨2, 32, 32, false⟩]⟩,
  ⟨8, [⟨2, 32, 40, false⟩, ⟨2, 32, 76, false⟩, ⟨2, 32, 132, false⟩]⟩,
  ⟨9, [⟨2, 32, 32, false⟩, ⟨2, 32, 0, false⟩, ⟨2, 32, 7, false⟩]⟩,
  ⟨12, [⟨3, 0, 0, false⟩]⟩,
  ⟨13, [⟨3, 0, 0, false⟩, ⟨3, 0, 7, false⟩, ⟨2, 32, 32, false⟩]⟩,
  ⟨15, [⟨2, 32, 0, false⟩, ⟨2, 24, 24, false⟩, ⟨2, 0, 32, false⟩]⟩,
  ⟨16, [⟨3, 0, 8, false⟩, ⟨3, 0, 18, false⟩, ⟨2, 32, 2, false⟩]⟩
]
theorem Step000_ok : Step000.all valid = true := by decide +kernel

end Mission53.RR.Reduction
