module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step013 : List Rule := [
  ⟨302, [⟨151, 76, 76, false⟩, ⟨10, 8, 108, false⟩, ⟨10, 12, 96, false⟩, ⟨107, 88, 76, false⟩, ⟨151, 77, 78, false⟩, ⟨161, 77, 77, false⟩, ⟨161, 76, 79, false⟩, ⟨178, 78, 79, false⟩, ⟨178, 79, 77, false⟩, ⟨161, 132, 135, false⟩, ⟨161, 133, 133, false⟩, ⟨161, 41, 41, false⟩, ⟨161, 40, 43, false⟩, ⟨178, 43, 41, false⟩, ⟨178, 42, 43, false⟩, ⟨202, 35, 34, false⟩, ⟨178, 132, 132, false⟩, ⟨178, 133, 134, false⟩, ⟨178, 134, 135, false⟩, ⟨178, 135, 133, false⟩]⟩,
  ⟨303, [⟨2, 24, 24, false⟩, ⟨127, 76, 32, false⟩, ⟨127, 76, 43, false⟩, ⟨127, 32, 76, true⟩, ⟨127, 40, 88, true⟩, ⟨180, 77, 77, false⟩, ⟨180, 79, 79, false⟩, ⟨180, 91, 91, false⟩, ⟨180, 89, 89, false⟩, ⟨208, 76, 76, false⟩, ⟨208, 90, 90, false⟩, ⟨208, 78, 78, false⟩, ⟨208, 88, 88, false⟩, ⟨211, 76, 76, false⟩, ⟨211, 88, 88, false⟩, ⟨211, 90, 90, false⟩, ⟨211, 78, 78, false⟩]⟩,
  ⟨304, [⟨208, 78, 76, false⟩]⟩,
  ⟨305, [⟨3, 0, 140, false⟩, ⟨109, 76, 76, false⟩, ⟨125, 76, 32, false⟩, ⟨151, 89, 78, false⟩, ⟨125, 32, 76, true⟩, ⟨182, 90, 79, false⟩, ⟨181, 77, 77, false⟩, ⟨184, 76, 91, false⟩, ⟨185, 79, 90, false⟩, ⟨182, 79, 90, true⟩, ⟨185, 90, 79, true⟩, ⟨184, 90, 90, true⟩, ⟨181, 8, 31, false⟩, ⟨208, 88, 90, false⟩, ⟨211, 78, 91, false⟩, ⟨208, 91, 89, false⟩, ⟨211, 79, 88, false⟩]⟩
]
theorem Step013_ok : Step013.all valid = true := by decide +kernel

end Mission53.RR.Reduction
