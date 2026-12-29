module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step003 : List Rule := [
  ⟨69, [⟨10, 72, 77, false⟩, ⟨3, 0, 108, false⟩, ⟨14, 2, 25, false⟩, ⟨16, 28, 55, false⟩, ⟨14, 18, 38, false⟩]⟩,
  ⟨71, [⟨17, 5, 73, false⟩]⟩,
  ⟨72, [⟨2, 5, 7, false⟩, ⟨11, 72, 32, false⟩, ⟨11, 76, 8, false⟩, ⟨17, 4, 73, false⟩, ⟨17, 2, 87, false⟩]⟩,
  ⟨73, [⟨13, 8, 76, false⟩]⟩,
  ⟨74, [⟨17, 0, 73, false⟩]⟩,
  ⟨75, [⟨3, 0, 72, false⟩, ⟨13, 76, 78, false⟩, ⟨13, 40, 42, false⟩, ⟨17, 4, 75, false⟩, ⟨17, 7, 74, false⟩]⟩,
  ⟨76, [⟨3, 0, 0, false⟩, ⟨14, 124, 108, false⟩, ⟨14, 132, 98, false⟩, ⟨14, 105, 66, false⟩, ⟨17, 7, 74, false⟩]⟩,
  ⟨77, [⟨3, 0, 165, false⟩, ⟨14, 78, 76, false⟩, ⟨14, 0, 24, false⟩, ⟨14, 100, 8, false⟩, ⟨17, 2, 74, false⟩]⟩
]
theorem Step003_ok : Step003.all valid = true := by decide +kernel

end Mission53.RR.Reduction
