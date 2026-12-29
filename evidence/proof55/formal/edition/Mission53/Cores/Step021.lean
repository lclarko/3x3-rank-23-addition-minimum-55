module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step021 : List Rule := [
  ⟨401, [⟨2, 24, 72, false⟩, ⟨164, 78, 76, false⟩, ⟨196, 91, 27, false⟩, ⟨195, 85, 75, false⟩, ⟨173, 22, 156, true⟩, ⟨199, 111, 32, true⟩, ⟨175, 23, 132, true⟩, ⟨201, 108, 158, true⟩, ⟨166, 80, 53, false⟩, ⟨241, 14, 19, false⟩, ⟨214, 153, 63, true⟩, ⟨238, 113, 62, true⟩, ⟨246, 13, 78, false⟩, ⟨213, 119, 69, true⟩, ⟨238, 3, 87, true⟩, ⟨234, 160, 45, true⟩, ⟨236, 117, 118, true⟩]⟩,
  ⟨402, [⟨3, 0, 72, false⟩, ⟨196, 78, 28, false⟩, ⟨164, 27, 42, true⟩, ⟨183, 134, 69, true⟩, ⟨184, 124, 70, true⟩, ⟨185, 80, 146, false⟩, ⟨200, 119, 12, true⟩, ⟨216, 39, 49, false⟩, ⟨172, 73, 167, false⟩, ⟨236, 9, 72, false⟩, ⟨218, 112, 164, false⟩, ⟨207, 49, 140, false⟩, ⟨213, 114, 157, false⟩, ⟨238, 58, 55, true⟩, ⟨234, 63, 16, true⟩, ⟨238, 119, 85, true⟩, ⟨214, 2, 67, true⟩]⟩,
  ⟨403, [⟨202, 32, 32, false⟩]⟩,
  ⟨404, [⟨2, 24, 72, false⟩, ⟨202, 33, 32, false⟩, ⟨225, 73, 77, false⟩, ⟨230, 9, 33, false⟩, ⟨230, 13, 41, false⟩, ⟨209, 82, 80, false⟩, ⟨217, 50, 53, false⟩, ⟨236, 62, 151, false⟩, ⟨236, 66, 163, false⟩, ⟨211, 145, 162, false⟩, ⟨246, 38, 39, false⟩, ⟨213, 3, 27, true⟩, ⟨214, 69, 69, true⟩, ⟨211, 165, 150, false⟩, ⟨246, 46, 47, false⟩, ⟨214, 57, 57, true⟩, ⟨213, 7, 31, true⟩]⟩,
  ⟨405, [⟨204, 32, 34, false⟩]⟩
]
theorem Step021_ok : Step021.all valid = true := by decide +kernel

end Mission53.RR.Reduction
