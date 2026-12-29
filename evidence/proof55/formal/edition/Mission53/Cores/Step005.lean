module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step005 : List Rule := [
  ⟨106, [⟨45, 76, 76, false⟩]⟩,
  ⟨107, [⟨35, 72, 32, true⟩]⟩,
  ⟨108, [⟨29, 72, 72, false⟩]⟩,
  ⟨110, [⟨29, 72, 76, false⟩]⟩,
  ⟨112, [⟨35, 73, 32, true⟩]⟩,
  ⟨114, [⟨45, 76, 76, false⟩]⟩,
  ⟨115, [⟨30, 72, 84, false⟩]⟩,
  ⟨116, [⟨47, 76, 76, false⟩]⟩,
  ⟨118, [⟨31, 72, 24, false⟩]⟩,
  ⟨119, [⟨11, 72, 24, false⟩, ⟨11, 72, 25, false⟩, ⟨14, 0, 0, false⟩, ⟨14, 4, 0, false⟩, ⟨32, 8, 32, true⟩, ⟨32, 12, 32, true⟩, ⟨43, 8, 25, false⟩, ⟨43, 12, 25, false⟩, ⟨19, 76, 8, false⟩]⟩,
  ⟨120, [⟨45, 32, 76, false⟩]⟩,
  ⟨121, [⟨55, 90, 76, false⟩]⟩,
  ⟨124, [⟨35, 32, 72, true⟩]⟩,
  ⟨128, [⟨57, 40, 74, false⟩]⟩,
  ⟨129, [⟨35, 40, 73, true⟩]⟩,
  ⟨130, [⟨35, 8, 32, true⟩]⟩,
  ⟨131, [⟨36, 76, 84, false⟩]⟩,
  ⟨134, [⟨35, 76, 77, true⟩]⟩,
  ⟨135, [⟨37, 24, 8, false⟩]⟩,
  ⟨136, [⟨57, 127, 83, false⟩]⟩,
  ⟨138, [⟨38, 76, 77, true⟩]⟩,
  ⟨139, [⟨57, 124, 83, false⟩]⟩,
  ⟨140, [⟨5, 76, 8, false⟩, ⟨14, 24, 0, false⟩, ⟨14, 24, 16, false⟩, ⟨43, 8, 32, false⟩, ⟨43, 12, 34, false⟩, ⟨40, 8, 24, false⟩, ⟨40, 12, 25, false⟩, ⟨43, 96, 38, false⟩, ⟨43, 108, 36, false⟩]⟩
]
theorem Step005_ok : Step005.all valid = true := by decide +kernel

end Mission53.RR.Reduction
