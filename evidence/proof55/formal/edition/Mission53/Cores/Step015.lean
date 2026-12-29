module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step015 : List Rule := [
  ⟨336, [⟨45, 76, 72, false⟩, ⟨45, 24, 0, false⟩, ⟨45, 8, 32, false⟩, ⟨68, 80, 82, false⟩, ⟨68, 48, 62, false⟩, ⟨68, 9, 109, false⟩, ⟨109, 32, 8, false⟩, ⟨142, 34, 96, false⟩, ⟨109, 72, 76, false⟩, ⟨183, 76, 40, false⟩, ⟨142, 25, 108, true⟩, ⟨142, 84, 1, false⟩, ⟨142, 12, 78, true⟩, ⟨183, 124, 32, true⟩, ⟨109, 0, 24, false⟩, ⟨142, 100, 38, true⟩, ⟨183, 26, 72, true⟩, ⟨231, 0, 0, false⟩, ⟨142, 102, 36, false⟩, ⟨183, 16, 0, true⟩, ⟨183, 8, 2, false⟩, ⟨183, 24, 120, false⟩]⟩,
  ⟨337, [⟨184, 78, 40, false⟩]⟩,
  ⟨338, [⟨180, 76, 32, false⟩]⟩,
  ⟨339, [⟨225, 72, 72, false⟩]⟩,
  ⟨340, [⟨196, 74, 26, false⟩]⟩,
  ⟨341, [⟨162, 78, 33, true⟩]⟩,
  ⟨342, [⟨184, 78, 41, false⟩]⟩,
  ⟨343, [⟨162, 76, 33, true⟩]⟩,
  ⟨344, [⟨164, 41, 41, true⟩]⟩,
  ⟨345, [⟨113, 124, 69, true⟩]⟩,
  ⟨346, [⟨164, 41, 41, true⟩]⟩,
  ⟨347, [⟨217, 122, 140, false⟩]⟩,
  ⟨348, [⟨211, 138, 30, false⟩]⟩,
  ⟨349, [⟨149, 25, 31, false⟩]⟩,
  ⟨350, [⟨225, 78, 90, false⟩]⟩,
  ⟨351, [⟨217, 135, 135, false⟩]⟩,
  ⟨355, [⟨125, 76, 93, false⟩]⟩,
  ⟨356, [⟨123, 72, 33, true⟩]⟩,
  ⟨360, [⟨125, 76, 81, false⟩]⟩,
  ⟨361, [⟨132, 79, 72, false⟩]⟩,
  ⟨363, [⟨175, 76, 76, false⟩]⟩,
  ⟨364, [⟨127, 76, 72, false⟩]⟩,
  ⟨365, [⟨127, 76, 72, false⟩]⟩,
  ⟨369, [⟨173, 78, 78, false⟩]⟩,
  ⟨370, [⟨162, 75, 5, true⟩]⟩,
  ⟨371, [⟨175, 91, 77, false⟩]⟩,
  ⟨374, [⟨146, 40, 85, false⟩]⟩,
  ⟨375, [⟨146, 34, 84, false⟩]⟩,
  ⟨377, [⟨1, 72, 72, false⟩, ⟨210, 108, 108, false⟩, ⟨210, 109, 109, false⟩, ⟨210, 96, 96, false⟩, ⟨210, 97, 97, false⟩, ⟨231, 144, 147, false⟩, ⟨240, 32, 32, false⟩, ⟨240, 25, 29, false⟩, ⟨240, 24, 30, false⟩, ⟨210, 105, 113, false⟩, ⟨210, 103, 119, false⟩, ⟨210, 101, 117, false⟩, ⟨210, 107, 115, false⟩, ⟨210, 104, 114, false⟩, ⟨210, 102, 116, false⟩, ⟨210, 106, 112, false⟩, ⟨210, 100, 118, false⟩]⟩
]
theorem Step015_ok : Step015.all valid = true := by decide +kernel

end Mission53.RR.Reduction
