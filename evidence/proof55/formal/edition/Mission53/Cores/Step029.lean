module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step029 : List Rule := [
  ⟨471, [⟨127, 32, 8, true⟩, ⟨127, 12, 40, false⟩, ⟨181, 26, 68, false⟩, ⟨181, 25, 71, false⟩, ⟨304, 88, 77, false⟩, ⟨337, 86, 78, false⟩, ⟨337, 87, 79, false⟩, ⟨341, 41, 158, true⟩, ⟨341, 152, 35, false⟩, ⟨346, 1, 148, false⟩, ⟨346, 2, 149, false⟩, ⟨346, 160, 5, true⟩, ⟨346, 161, 6, true⟩, ⟨317, 13, 9, false⟩, ⟨368, 88, 12, false⟩, ⟨368, 89, 15, false⟩, ⟨316, 74, 74, false⟩, ⟨316, 73, 75, false⟩, ⟨381, 40, 33, false⟩, ⟨368, 8, 76, true⟩, ⟨368, 11, 77, true⟩, ⟨354, 74, 57, true⟩, ⟨312, 47, 148, false⟩, ⟨396, 77, 158, false⟩, ⟨354, 73, 59, true⟩, ⟨396, 78, 156, false⟩, ⟨312, 45, 149, false⟩, ⟨402, 143, 33, true⟩, ⟨394, 73, 167, true⟩, ⟨402, 142, 35, true⟩, ⟨394, 74, 165, true⟩, ⟨402, 41, 123, false⟩, ⟨394, 147, 85, false⟩, ⟨396, 71, 74, false⟩, ⟨312, 161, 37, true⟩, ⟨354, 71, 85, false⟩, ⟨354, 69, 86, false⟩, ⟨312, 160, 39, true⟩, ⟨396, 69, 75, false⟩, ⟨394, 145, 86, false⟩, ⟨402, 43, 122, false⟩, ⟨386, 129, 129, false⟩, ⟨362, 113, 71, false⟩, ⟨407, 75, 87, false⟩, ⟨401, 60, 62, false⟩, ⟨401, 64, 67, true⟩, ⟨406, 18, 107, false⟩, ⟨320, 67, 163, false⟩, ⟨407, 72, 84, false⟩, ⟨362, 112, 68, false⟩, ⟨386, 131, 128, false⟩, ⟨406, 17, 106, false⟩, ⟨320, 65, 161, false⟩, ⟨401, 66, 64, true⟩, ⟨401, 63, 60, false⟩]⟩,
  ⟨473, [⟨3, 0, 87, false⟩, ⟨339, 84, 76, false⟩, ⟨339, 85, 77, false⟩, ⟨310, 40, 8, true⟩, ⟨343, 40, 158, true⟩, ⟨322, 72, 72, false⟩, ⟨322, 75, 73, false⟩, ⟨343, 153, 33, false⟩, ⟨310, 13, 33, false⟩, ⟨362, 86, 100, false⟩, ⟨395, 91, 158, false⟩, ⟨357, 73, 2, false⟩, ⟨367, 10, 10, true⟩, ⟨372, 86, 4, false⟩, ⟨372, 66, 111, true⟩, ⟨372, 94, 105, false⟩, ⟨401, 37, 111, true⟩, ⟨372, 1, 72, true⟩, ⟨372, 96, 63, false⟩, ⟨367, 15, 15, false⟩, ⟨357, 7, 87, true⟩, ⟨362, 155, 26, false⟩, ⟨395, 153, 77, true⟩, ⟨401, 96, 44, false⟩, ⟨372, 115, 80, true⟩, ⟨404, 80, 92, false⟩, ⟨375, 17, 20, false⟩, ⟨406, 22, 115, false⟩, ⟨374, 65, 62, false⟩, ⟨404, 83, 95, false⟩, ⟨375, 18, 23, false⟩, ⟨374, 67, 60, false⟩, ⟨406, 20, 112, false⟩]⟩
]
theorem Step029_ok : Step029.all valid = true := by decide +kernel

end Mission53.RR.Reduction
