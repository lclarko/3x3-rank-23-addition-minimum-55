module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step027 : List Rule := [
  ⟨465, [⟨3, 0, 63, false⟩, ⟨302, 40, 40, false⟩, ⟨330, 84, 76, false⟩, ⟨330, 8, 132, false⟩, ⟨333, 97, 43, false⟩, ⟨315, 72, 72, false⟩, ⟨373, 15, 55, false⟩, ⟨394, 77, 77, false⟩, ⟨368, 162, 19, false⟩, ⟨396, 88, 8, false⟩, ⟨359, 137, 56, true⟩, ⟨359, 80, 113, false⟩, ⟨362, 73, 3, false⟩, ⟨315, 108, 108, false⟩, ⟨394, 33, 33, true⟩, ⟨373, 75, 7, false⟩, ⟨368, 123, 118, true⟩, ⟨322, 13, 13, false⟩, ⟨368, 167, 38, true⟩, ⟨368, 102, 143, false⟩, ⟨373, 111, 27, false⟩, ⟨306, 4, 28, false⟩, ⟨395, 43, 86, false⟩, ⟨362, 13, 31, false⟩, ⟨359, 105, 92, true⟩, ⟨403, 40, 40, false⟩, ⟨396, 46, 114, false⟩, ⟨396, 102, 62, false⟩, ⟨404, 41, 41, false⟩, ⟨306, 52, 48, false⟩, ⟨362, 109, 51, false⟩, ⟨395, 110, 127, true⟩, ⟨359, 156, 61, false⟩]⟩,
  ⟨466, [⟨302, 40, 40, false⟩]⟩,
  ⟨467, [⟨146, 31, 114, true⟩, ⟨146, 25, 104, true⟩, ⟨146, 8, 9, true⟩, ⟨146, 41, 101, true⟩, ⟨146, 13, 12, true⟩, ⟨146, 32, 119, true⟩, ⟨146, 3, 2, true⟩, ⟨146, 6, 7, true⟩, ⟨334, 72, 76, false⟩, ⟨334, 73, 89, false⟩, ⟨334, 80, 95, false⟩, ⟨303, 76, 78, false⟩, ⟨367, 76, 8, false⟩, ⟨367, 90, 13, false⟩, ⟨303, 81, 83, false⟩, ⟨303, 73, 75, false⟩, ⟨378, 73, 73, false⟩, ⟨367, 8, 76, true⟩, ⟨367, 9, 78, true⟩, ⟨367, 12, 88, true⟩, ⟨367, 13, 90, true⟩, ⟨367, 95, 18, false⟩, ⟨367, 19, 93, true⟩, ⟨367, 93, 19, false⟩, ⟨367, 18, 95, true⟩, ⟨367, 6, 73, true⟩, ⟨367, 7, 75, true⟩, ⟨367, 87, 3, false⟩, ⟨367, 83, 22, false⟩, ⟨367, 23, 81, true⟩, ⟨367, 81, 23, false⟩, ⟨367, 22, 83, true⟩, ⟨367, 3, 87, true⟩, ⟨367, 73, 6, false⟩, ⟨367, 2, 85, true⟩, ⟨407, 76, 76, false⟩, ⟨407, 90, 90, false⟩, ⟨408, 75, 87, false⟩, ⟨408, 83, 93, false⟩, ⟨407, 78, 78, false⟩, ⟨407, 88, 88, false⟩, ⟨408, 73, 85, false⟩, ⟨408, 81, 95, false⟩, ⟨407, 75, 87, false⟩, ⟨407, 87, 75, false⟩, ⟨407, 93, 83, false⟩, ⟨407, 81, 95, false⟩, ⟨407, 85, 73, false⟩, ⟨407, 73, 85, false⟩, ⟨407, 95, 81, false⟩, ⟨407, 83, 93, false⟩]⟩
]
theorem Step027_ok : Step027.all valid = true := by decide +kernel

end Mission53.RR.Reduction
