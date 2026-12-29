module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step018 : List Rule := [
  ⟨387, [⟨180, 73, 75, false⟩, ⟨195, 146, 104, false⟩, ⟨172, 102, 100, false⟩, ⟨200, 147, 150, true⟩, ⟨200, 150, 147, false⟩, ⟨2, 24, 72, false⟩, ⟨159, 76, 78, false⟩, ⟨181, 79, 27, false⟩, ⟨229, 99, 127, false⟩, ⟨235, 80, 107, false⟩, ⟨235, 107, 80, true⟩, ⟨175, 17, 94, true⟩, ⟨175, 94, 17, false⟩, ⟨244, 118, 130, false⟩, ⟨216, 69, 69, false⟩, ⟨166, 106, 164, false⟩, ⟨166, 65, 118, true⟩]⟩,
  ⟨388, [⟨2, 24, 72, false⟩, ⟨159, 88, 91, false⟩, ⟨181, 79, 29, false⟩, ⟨179, 75, 75, false⟩, ⟨229, 97, 125, false⟩, ⟨235, 85, 117, false⟩, ⟨175, 3, 85, true⟩, ⟨235, 117, 85, true⟩, ⟨175, 85, 3, false⟩, ⟨178, 166, 164, false⟩, ⟨244, 114, 4, false⟩, ⟨226, 58, 159, false⟩, ⟨172, 162, 160, false⟩, ⟨162, 146, 114, true⟩, ⟨235, 158, 106, true⟩, ⟨162, 114, 146, false⟩, ⟨235, 106, 158, false⟩]⟩,
  ⟨389, [⟨1, 72, 72, false⟩, ⟨216, 157, 157, false⟩, ⟨216, 156, 156, false⟩, ⟨160, 20, 146, false⟩, ⟨207, 152, 154, false⟩, ⟨192, 166, 167, false⟩, ⟨241, 153, 155, false⟩, ⟨244, 18, 166, false⟩, ⟨244, 17, 167, false⟩, ⟨194, 144, 113, false⟩, ⟨246, 163, 162, false⟩, ⟨175, 52, 104, false⟩, ⟨175, 107, 53, true⟩, ⟨175, 104, 52, true⟩, ⟨175, 53, 107, false⟩, ⟨194, 146, 112, false⟩, ⟨246, 162, 163, false⟩]⟩
]
theorem Step018_ok : Step018.all valid = true := by decide +kernel

end Mission53.RR.Reduction
