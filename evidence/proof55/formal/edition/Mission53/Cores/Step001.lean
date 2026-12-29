module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step001 : List Rule := [
  ⟨17, [⟨3, 0, 1, false⟩, ⟨3, 0, 72, false⟩, ⟨3, 0, 166, false⟩]⟩,
  ⟨19, [⟨5, 76, 76, false⟩]⟩,
  ⟨21, [⟨7, 76, 76, false⟩]⟩,
  ⟨22, [⟨5, 76, 76, false⟩]⟩,
  ⟨26, [⟨7, 76, 12, false⟩]⟩,
  ⟨30, [⟨10, 72, 72, false⟩]⟩,
  ⟨32, [⟨11, 76, 76, false⟩]⟩,
  ⟨34, [⟨2, 32, 32, false⟩, ⟨11, 72, 32, false⟩, ⟨11, 73, 32, false⟩, ⟨11, 32, 72, false⟩, ⟨11, 32, 73, false⟩]⟩,
  ⟨37, [⟨11, 32, 72, false⟩]⟩,
  ⟨38, [⟨11, 40, 73, false⟩]⟩,
  ⟨39, [⟨13, 76, 76, false⟩]⟩,
  ⟨42, [⟨12, 72, 32, false⟩]⟩,
  ⟨43, [⟨14, 32, 72, false⟩]⟩,
  ⟨44, [⟨14, 32, 73, false⟩]⟩,
  ⟨46, [⟨10, 72, 84, false⟩]⟩,
  ⟨48, [⟨10, 72, 72, false⟩]⟩,
  ⟨49, [⟨10, 72, 76, false⟩]⟩,
  ⟨51, [⟨3, 0, 8, false⟩, ⟨7, 76, 34, false⟩, ⟨11, 76, 80, false⟩, ⟨16, 33, 80, false⟩, ⟨16, 35, 82, false⟩]⟩
]
theorem Step001_ok : Step001.all valid = true := by decide +kernel

end Mission53.RR.Reduction
