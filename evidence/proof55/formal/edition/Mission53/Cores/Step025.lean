module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step025 : List Rule := [
  ⟨451, [⟨2, 0, 2, false⟩, ⟨282, 72, 76, false⟩, ⟨282, 72, 81, false⟩, ⟨353, 77, 4, false⟩, ⟨353, 76, 7, false⟩, ⟨353, 72, 11, false⟩, ⟨353, 81, 22, false⟩, ⟨353, 80, 21, false⟩, ⟨353, 73, 9, false⟩, ⟨353, 4, 77, true⟩, ⟨353, 7, 76, true⟩, ⟨383, 88, 76, false⟩, ⟨383, 91, 77, false⟩, ⟨382, 72, 79, false⟩, ⟨373, 4, 55, false⟩, ⟨373, 7, 53, false⟩, ⟨382, 73, 78, false⟩, ⟨353, 9, 93, true⟩, ⟨353, 4, 84, true⟩, ⟨382, 77, 84, false⟩, ⟨373, 11, 61, false⟩, ⟨373, 22, 69, false⟩, ⟨382, 81, 93, false⟩, ⟨383, 75, 81, false⟩, ⟨383, 92, 72, false⟩, ⟨353, 7, 87, true⟩, ⟨353, 9, 73, true⟩, ⟨373, 9, 63, false⟩, ⟨382, 76, 87, false⟩, ⟨383, 95, 73, false⟩, ⟨383, 74, 80, false⟩, ⟨382, 80, 94, false⟩, ⟨373, 21, 70, false⟩]⟩,
  ⟨452, [⟨384, 76, 76, false⟩]⟩,
  ⟨453, [⟨96, 76, 76, false⟩, ⟨194, 146, 112, false⟩, ⟨194, 144, 113, false⟩, ⟨160, 20, 146, false⟩, ⟨332, 13, 41, false⟩, ⟨299, 92, 146, false⟩, ⟨299, 93, 144, false⟩, ⟨299, 146, 92, true⟩, ⟨299, 144, 93, true⟩, ⟨347, 57, 56, false⟩, ⟨350, 69, 68, false⟩, ⟨106, 32, 32, false⟩, ⟨323, 92, 93, false⟩, ⟨85, 3, 3, false⟩, ⟨85, 0, 0, false⟩, ⟨289, 72, 0, false⟩, ⟨353, 82, 70, false⟩, ⟨353, 81, 68, false⟩, ⟨289, 75, 3, false⟩, ⟨289, 0, 72, true⟩, ⟨353, 70, 82, true⟩, ⟨353, 68, 81, true⟩, ⟨289, 3, 75, true⟩, ⟨386, 76, 76, false⟩, ⟨387, 76, 76, false⟩, ⟨387, 79, 79, false⟩, ⟨388, 76, 76, false⟩, ⟨388, 79, 79, false⟩, ⟨390, 76, 76, false⟩, ⟨314, 8, 8, false⟩, ⟨314, 11, 11, false⟩, ⟨392, 33, 33, false⟩, ⟨380, 32, 32, false⟩, ⟨394, 76, 76, false⟩, ⟨368, 21, 148, true⟩, ⟨368, 23, 150, true⟩, ⟨394, 79, 79, false⟩, ⟨394, 76, 76, true⟩, ⟨368, 148, 21, false⟩, ⟨368, 150, 23, false⟩, ⟨394, 79, 79, true⟩, ⟨389, 18, 166, false⟩, ⟨389, 17, 167, false⟩, ⟨382, 40, 40, false⟩, ⟨321, 13, 13, false⟩]⟩
]
theorem Step025_ok : Step025.all valid = true := by decide +kernel

end Mission53.RR.Reduction
