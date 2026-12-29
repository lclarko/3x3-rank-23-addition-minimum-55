module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step006 : List Rule := [
  ⟨141, [⟨10, 8, 76, false⟩, ⟨10, 12, 77, false⟩, ⟨5, 76, 8, false⟩, ⟨44, 72, 24, false⟩, ⟨44, 84, 25, false⟩, ⟨56, 133, 86, false⟩, ⟨56, 125, 85, false⟩, ⟨62, 33, 94, false⟩, ⟨62, 41, 93, false⟩]⟩,
  ⟨143, [⟨62, 33, 94, false⟩]⟩,
  ⟨144, [⟨7, 76, 134, false⟩, ⟨14, 24, 0, false⟩, ⟨10, 8, 80, false⟩, ⟨14, 26, 16, false⟩, ⟨10, 12, 77, false⟩]⟩,
  ⟨147, [⟨3, 0, 72, false⟩, ⟨29, 72, 72, false⟩, ⟨45, 40, 40, false⟩, ⟨45, 26, 26, false⟩, ⟨45, 27, 27, false⟩, ⟨63, 0, 0, false⟩, ⟨65, 76, 76, false⟩, ⟨65, 72, 72, false⟩, ⟨65, 73, 73, false⟩]⟩,
  ⟨148, [⟨29, 72, 73, false⟩]⟩,
  ⟨149, [⟨63, 0, 0, false⟩]⟩,
  ⟨150, [⟨64, 72, 72, false⟩]⟩,
  ⟨151, [⟨65, 72, 72, false⟩]⟩,
  ⟨153, [⟨65, 25, 36, false⟩]⟩,
  ⟨154, [⟨68, 80, 80, false⟩]⟩,
  ⟨155, [⟨68, 82, 92, false⟩]⟩,
  ⟨156, [⟨3, 0, 166, false⟩, ⟨31, 72, 32, false⟩, ⟨32, 76, 8, false⟩, ⟨71, 78, 76, false⟩, ⟨71, 89, 90, false⟩, ⟨72, 72, 0, false⟩, ⟨55, 1, 8, true⟩, ⟨55, 6, 13, true⟩, ⟨55, 7, 13, true⟩]⟩
]
theorem Step006_ok : Step006.all valid = true := by decide +kernel

end Mission53.RR.Reduction
