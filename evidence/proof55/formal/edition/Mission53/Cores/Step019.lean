module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step019 : List Rule := [
  ⟨390, [⟨3, 0, 166, false⟩, ⟨181, 76, 28, false⟩, ⟨181, 79, 29, false⟩, ⟨180, 74, 72, false⟩, ⟨180, 73, 75, false⟩, ⟨201, 80, 106, false⟩, ⟨201, 105, 83, true⟩, ⟨201, 83, 105, false⟩, ⟨201, 106, 80, true⟩, ⟨204, 5, 160, false⟩, ⟨207, 69, 71, false⟩, ⟨217, 112, 113, false⟩, ⟨225, 153, 70, false⟩, ⟨242, 104, 107, false⟩, ⟨230, 164, 63, false⟩, ⟨230, 165, 60, false⟩, ⟨242, 107, 104, false⟩]⟩,
  ⟨391, [⟨160, 32, 32, false⟩]⟩,
  ⟨392, [⟨2, 24, 72, false⟩, ⟨160, 32, 32, false⟩, ⟨188, 10, 10, false⟩, ⟨188, 75, 75, false⟩, ⟨220, 158, 159, false⟩, ⟨235, 73, 63, false⟩, ⟨235, 105, 8, true⟩, ⟨235, 106, 11, true⟩, ⟨164, 94, 148, false⟩, ⟨235, 63, 73, true⟩, ⟨235, 8, 105, false⟩, ⟨235, 11, 106, false⟩, ⟨164, 148, 94, true⟩, ⟨232, 69, 70, false⟩, ⟨246, 79, 79, false⟩, ⟨246, 33, 33, false⟩, ⟨207, 69, 71, false⟩]⟩,
  ⟨393, [⟨243, 76, 9, false⟩]⟩,
  ⟨394, [⟨3, 0, 81, false⟩, ⟨161, 76, 76, false⟩, ⟨188, 13, 9, false⟩, ⟨189, 75, 75, false⟩, ⟨170, 12, 132, true⟩, ⟨173, 8, 8, true⟩, ⟨164, 47, 156, true⟩, ⟨200, 100, 57, true⟩, ⟨235, 81, 160, false⟩, ⟨216, 7, 31, false⟩, ⟨184, 106, 94, true⟩, ⟨175, 153, 14, false⟩, ⟨166, 68, 39, false⟩, ⟨238, 113, 153, false⟩, ⟨236, 148, 63, true⟩, ⟨213, 54, 49, false⟩, ⟨246, 163, 162, false⟩]⟩
]
theorem Step019_ok : Step019.all valid = true := by decide +kernel

end Mission53.RR.Reduction
