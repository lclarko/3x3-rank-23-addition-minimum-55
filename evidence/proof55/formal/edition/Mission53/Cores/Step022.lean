module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step022 : List Rule := [
  ⟨406, [⟨2, 24, 26, false⟩, ⟨230, 110, 34, false⟩, ⟨230, 109, 35, false⟩, ⟨230, 96, 40, false⟩, ⟨230, 99, 41, false⟩, ⟨218, 159, 159, false⟩, ⟨218, 156, 156, false⟩, ⟨218, 154, 154, false⟩, ⟨218, 153, 153, false⟩, ⟨234, 17, 60, true⟩, ⟨213, 105, 45, false⟩, ⟨213, 107, 44, false⟩, ⟨234, 16, 61, true⟩, ⟨234, 61, 16, false⟩, ⟨213, 44, 107, true⟩, ⟨213, 45, 105, true⟩, ⟨234, 60, 17, false⟩]⟩,
  ⟨407, [⟨2, 24, 12, false⟩, ⟨208, 78, 76, false⟩, ⟨209, 5, 5, false⟩, ⟨214, 167, 18, false⟩, ⟨212, 127, 60, false⟩, ⟨210, 85, 87, false⟩, ⟨241, 75, 75, false⟩, ⟨214, 18, 167, true⟩, ⟨212, 60, 127, false⟩, ⟨217, 96, 2, false⟩, ⟨236, 57, 74, false⟩, ⟨208, 4, 121, false⟩, ⟨236, 80, 67, true⟩, ⟨234, 51, 47, true⟩, ⟨213, 50, 138, true⟩, ⟨213, 141, 68, false⟩, ⟨234, 66, 37, false⟩]⟩,
  ⟨408, [⟨2, 24, 8, false⟩, ⟨207, 78, 76, false⟩, ⟨233, 75, 91, false⟩, ⟨238, 43, 149, false⟩, ⟨212, 127, 60, false⟩, ⟨207, 73, 75, false⟩, ⟨237, 147, 69, false⟩, ⟨211, 149, 132, false⟩, ⟨234, 161, 133, false⟩, ⟨212, 58, 130, false⟩, ⟨211, 164, 137, false⟩, ⟨211, 155, 141, false⟩, ⟨212, 141, 55, false⟩, ⟨234, 147, 140, false⟩, ⟨238, 144, 28, true⟩, ⟨211, 44, 154, false⟩, ⟨212, 52, 143, false⟩]⟩,
  ⟨409, [⟨214, 76, 77, false⟩]⟩
]
theorem Step022_ok : Step022.all valid = true := by decide +kernel

end Mission53.RR.Reduction
