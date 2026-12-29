module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step009 : List Rule := [
  ⟨205, [⟨3, 0, 140, false⟩, ⟨47, 76, 90, false⟩, ⟨47, 32, 132, false⟩, ⟨65, 40, 41, false⟩, ⟨65, 132, 134, false⟩, ⟨80, 17, 20, false⟩, ⟨80, 18, 22, false⟩, ⟨80, 20, 17, true⟩, ⟨80, 22, 18, true⟩]⟩,
  ⟨215, [⟨45, 2, 2, false⟩]⟩,
  ⟨219, [⟨46, 40, 14, false⟩]⟩,
  ⟨220, [⟨68, 7, 60, false⟩]⟩,
  ⟨222, [⟨45, 76, 84, false⟩]⟩,
  ⟨223, [⟨47, 72, 78, false⟩]⟩,
  ⟨224, [⟨47, 76, 84, false⟩]⟩,
  ⟨226, [⟨57, 127, 59, false⟩]⟩,
  ⟨227, [⟨57, 127, 59, false⟩]⟩,
  ⟨228, [⟨47, 72, 77, false⟩]⟩,
  ⟨231, [⟨10, 72, 76, false⟩, ⟨10, 8, 32, false⟩, ⟨10, 12, 69, false⟩, ⟨10, 2, 7, false⟩, ⟨10, 0, 24, false⟩, ⟨10, 1, 55, false⟩]⟩,
  ⟨233, [⟨68, 82, 82, false⟩]⟩,
  ⟨234, [⟨10, 72, 77, false⟩, ⟨56, 40, 56, false⟩, ⟨62, 32, 43, false⟩, ⟨78, 160, 143, false⟩, ⟨56, 24, 0, false⟩, ⟨56, 48, 30, true⟩, ⟨56, 137, 104, false⟩, ⟨62, 12, 78, true⟩, ⟨78, 37, 19, false⟩, ⟨61, 1, 74, true⟩, ⟨82, 129, 26, false⟩, ⟨57, 58, 127, true⟩, ⟨79, 126, 132, false⟩]⟩
]
theorem Step009_ok : Step009.all valid = true := by decide +kernel

end Mission53.RR.Reduction
