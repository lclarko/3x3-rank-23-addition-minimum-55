module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step008 : List Rule := [
  ⟨200, [⟨1, 72, 1, false⟩, ⟨56, 32, 77, true⟩, ⟨57, 97, 43, true⟩, ⟨76, 124, 125, false⟩, ⟨83, 35, 42, false⟩, ⟨76, 3, 144, false⟩, ⟨57, 62, 164, true⟩, ⟨84, 13, 25, false⟩, ⟨62, 5, 10, true⟩]⟩,
  ⟨202, [⟨3, 0, 73, false⟩, ⟨47, 76, 76, false⟩, ⟨47, 40, 40, false⟩, ⟨65, 72, 72, false⟩, ⟨76, 77, 77, false⟩, ⟨76, 41, 41, false⟩, ⟨68, 42, 43, false⟩, ⟨65, 8, 8, false⟩, ⟨68, 34, 35, false⟩]⟩,
  ⟨203, [⟨3, 0, 97, false⟩, ⟨47, 76, 88, false⟩, ⟨47, 40, 124, false⟩, ⟨63, 0, 0, false⟩, ⟨67, 32, 35, false⟩, ⟨69, 5, 26, false⟩, ⟨69, 6, 27, false⟩, ⟨69, 0, 28, false⟩, ⟨69, 2, 31, false⟩]⟩,
  ⟨204, [⟨47, 76, 88, false⟩, ⟨47, 32, 133, false⟩, ⟨47, 40, 125, false⟩, ⟨83, 42, 41, false⟩, ⟨83, 43, 40, false⟩, ⟨83, 41, 42, false⟩, ⟨83, 40, 43, false⟩, ⟨83, 34, 33, false⟩, ⟨83, 35, 32, false⟩, ⟨83, 32, 35, false⟩, ⟨83, 33, 34, false⟩, ⟨66, 32, 32, false⟩, ⟨64, 72, 72, false⟩, ⟨64, 12, 15, false⟩, ⟨64, 8, 11, false⟩]⟩
]
theorem Step008_ok : Step008.all valid = true := by decide +kernel

end Mission53.RR.Reduction
