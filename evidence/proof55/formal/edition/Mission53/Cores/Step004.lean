module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step004 : List Rule := [
  ⟨78, [⟨14, 78, 76, false⟩, ⟨14, 4, 26, false⟩, ⟨14, 101, 13, false⟩, ⟨14, 113, 67, false⟩, ⟨2, 5, 6, false⟩]⟩,
  ⟨80, [⟨3, 0, 87, false⟩, ⟨14, 78, 77, false⟩, ⟨14, 2, 25, false⟩, ⟨14, 98, 40, false⟩, ⟨14, 105, 66, false⟩]⟩,
  ⟨81, [⟨3, 0, 72, false⟩, ⟨14, 76, 79, false⟩, ⟨16, 32, 71, false⟩, ⟨16, 52, 54, false⟩, ⟨17, 5, 86, false⟩]⟩,
  ⟨86, [⟨20, 76, 76, false⟩]⟩,
  ⟨87, [⟨5, 76, 76, false⟩, ⟨5, 76, 32, false⟩, ⟨5, 76, 40, false⟩, ⟨19, 32, 76, false⟩, ⟨19, 40, 76, false⟩, ⟨19, 32, 32, false⟩, ⟨19, 40, 32, false⟩, ⟨19, 32, 40, false⟩, ⟨19, 40, 40, false⟩]⟩,
  ⟨89, [⟨23, 32, 72, false⟩]⟩,
  ⟨90, [⟨20, 76, 72, false⟩]⟩,
  ⟨93, [⟨29, 72, 72, false⟩]⟩,
  ⟨94, [⟨30, 76, 76, false⟩]⟩,
  ⟨95, [⟨31, 72, 32, false⟩]⟩,
  ⟨98, [⟨31, 32, 72, true⟩]⟩,
  ⟨99, [⟨33, 76, 76, false⟩]⟩,
  ⟨102, [⟨32, 76, 76, false⟩]⟩,
  ⟨103, [⟨35, 76, 76, true⟩]⟩,
  ⟨104, [⟨32, 73, 40, false⟩]⟩,
  ⟨105, [⟨29, 72, 72, false⟩]⟩
]
theorem Step004_ok : Step004.all valid = true := by decide +kernel

end Mission53.RR.Reduction
