module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step010 : List Rule := [
  ⟨239, [⟨3, 0, 73, false⟩, ⟨68, 73, 80, false⟩, ⟨68, 84, 93, false⟩, ⟨76, 54, 54, false⟩, ⟨76, 53, 53, false⟩, ⟨79, 97, 113, false⟩, ⟨81, 137, 48, false⟩, ⟨79, 108, 106, false⟩, ⟨81, 123, 64, false⟩]⟩,
  ⟨241, [⟨3, 0, 97, false⟩, ⟨65, 25, 25, false⟩, ⟨68, 83, 84, false⟩, ⟨82, 1, 0, false⟩, ⟨81, 5, 42, false⟩, ⟨77, 61, 57, false⟩, ⟨77, 64, 68, false⟩, ⟨69, 103, 141, false⟩, ⟨81, 14, 44, false⟩]⟩,
  ⟨242, [⟨3, 0, 81, false⟩, ⟨64, 72, 73, false⟩, ⟨69, 72, 76, false⟩, ⟨84, 53, 133, false⟩, ⟨82, 1, 0, false⟩, ⟨84, 69, 131, false⟩, ⟨82, 20, 10, false⟩, ⟨84, 63, 142, false⟩, ⟨82, 15, 16, false⟩]⟩,
  ⟨243, [⟨85, 3, 3, false⟩]⟩,
  ⟨245, [⟨75, 40, 40, false⟩]⟩,
  ⟨246, [⟨3, 0, 0, false⟩, ⟨83, 38, 30, false⟩, ⟨79, 1, 32, false⟩, ⟨82, 25, 24, false⟩, ⟨82, 0, 1, false⟩, ⟨77, 23, 137, true⟩, ⟨76, 103, 154, false⟩, ⟨77, 57, 45, false⟩, ⟨76, 154, 103, false⟩]⟩,
  ⟨247, [⟨85, 1, 0, false⟩]⟩,
  ⟨248, [⟨88, 76, 76, false⟩]⟩,
  ⟨249, [⟨88, 76, 76, false⟩]⟩,
  ⟨250, [⟨93, 76, 76, false⟩]⟩,
  ⟨251, [⟨96, 76, 76, false⟩]⟩,
  ⟨252, [⟨95, 72, 32, false⟩]⟩,
  ⟨253, [⟨96, 76, 76, false⟩]⟩
]
theorem Step010_ok : Step010.all valid = true := by decide +kernel

end Mission53.RR.Reduction
