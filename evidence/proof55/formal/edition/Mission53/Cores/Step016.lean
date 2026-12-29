module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step016 : List Rule := [
  ⟨378, [⟨2, 0, 8, false⟩, ⟨148, 76, 79, false⟩, ⟨148, 72, 95, false⟩, ⟨229, 111, 135, false⟩, ⟨229, 99, 127, false⟩, ⟨229, 106, 129, false⟩, ⟨229, 104, 130, false⟩, ⟨229, 101, 143, false⟩, ⟨229, 119, 121, false⟩, ⟨217, 56, 56, false⟩, ⟨241, 78, 78, false⟩, ⟨241, 81, 83, false⟩, ⟨217, 62, 63, false⟩, ⟨237, 149, 49, false⟩, ⟨237, 147, 56, false⟩, ⟨241, 73, 87, false⟩, ⟨241, 75, 85, false⟩]⟩,
  ⟨379, [⟨2, 0, 2, false⟩, ⟨152, 72, 76, false⟩, ⟨152, 73, 77, false⟩, ⟨229, 96, 124, false⟩, ⟨229, 97, 125, false⟩, ⟨229, 104, 121, false⟩, ⟨229, 100, 128, false⟩, ⟨229, 101, 129, false⟩, ⟨229, 105, 120, false⟩, ⟨242, 73, 81, false⟩, ⟨242, 72, 80, false⟩, ⟨212, 152, 152, false⟩, ⟨212, 153, 153, false⟩, ⟨212, 149, 144, false⟩, ⟨212, 145, 148, false⟩, ⟨212, 144, 149, false⟩, ⟨212, 148, 145, false⟩]⟩,
  ⟨380, [⟨2, 5, 7, false⟩, ⟨153, 72, 76, false⟩, ⟨153, 75, 79, false⟩, ⟨194, 34, 0, false⟩, ⟨194, 33, 3, false⟩, ⟨196, 20, 59, true⟩, ⟨235, 93, 12, false⟩, ⟨196, 22, 56, true⟩, ⟨235, 92, 14, false⟩, ⟨196, 59, 20, false⟩, ⟨235, 12, 93, true⟩, ⟨196, 56, 22, false⟩, ⟨235, 14, 92, true⟩, ⟨241, 76, 76, false⟩, ⟨241, 79, 79, false⟩, ⟨242, 73, 81, false⟩, ⟨242, 74, 82, false⟩]⟩
]
theorem Step016_ok : Step016.all valid = true := by decide +kernel

end Mission53.RR.Reduction
