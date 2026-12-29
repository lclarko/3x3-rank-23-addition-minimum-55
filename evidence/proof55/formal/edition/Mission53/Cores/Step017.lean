module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step017 : List Rule := [
  ⟨382, [⟨2, 0, 8, false⟩, ⟨150, 76, 79, false⟩, ⟨155, 73, 77, false⟩, ⟨194, 35, 1, false⟩, ⟨193, 111, 111, false⟩, ⟨235, 86, 15, false⟩, ⟨235, 84, 14, false⟩, ⟨173, 5, 158, true⟩, ⟨216, 31, 101, false⟩, ⟨235, 15, 86, true⟩, ⟨235, 14, 84, true⟩, ⟨173, 158, 5, false⟩, ⟨216, 101, 31, false⟩, ⟨240, 25, 29, false⟩, ⟨217, 60, 61, false⟩, ⟨212, 155, 155, false⟩, ⟨242, 86, 94, false⟩]⟩,
  ⟨383, [⟨2, 32, 40, false⟩, ⟨199, 100, 159, true⟩, ⟨199, 155, 116, false⟩, ⟨196, 9, 56, true⟩, ⟨173, 10, 157, true⟩, ⟨166, 26, 11, true⟩, ⟨235, 93, 12, false⟩, ⟨216, 37, 102, false⟩, ⟨235, 87, 13, false⟩, ⟨216, 31, 101, false⟩, ⟨235, 8, 81, true⟩, ⟨166, 13, 47, false⟩, ⟨173, 153, 14, false⟩, ⟨196, 68, 13, false⟩, ⟨216, 118, 45, false⟩, ⟨216, 117, 27, false⟩, ⟨235, 9, 75, true⟩]⟩,
  ⟨384, [⟨243, 76, 76, false⟩]⟩,
  ⟨385, [⟨243, 76, 76, false⟩]⟩,
  ⟨386, [⟨2, 32, 32, false⟩, ⟨173, 72, 0, false⟩, ⟨173, 0, 72, true⟩, ⟨200, 94, 106, false⟩, ⟨200, 106, 94, true⟩, ⟨200, 95, 105, false⟩, ⟨200, 105, 95, true⟩, ⟨173, 3, 75, true⟩, ⟨173, 75, 3, false⟩, ⟨238, 153, 113, true⟩, ⟨238, 113, 153, false⟩, ⟨218, 67, 117, false⟩, ⟨218, 117, 67, false⟩, ⟨218, 116, 65, false⟩, ⟨218, 65, 116, false⟩, ⟨238, 155, 112, true⟩, ⟨238, 112, 155, false⟩]⟩
]
theorem Step017_ok : Step017.all valid = true := by decide +kernel

end Mission53.RR.Reduction
