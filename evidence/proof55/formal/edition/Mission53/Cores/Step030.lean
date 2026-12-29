module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step030 : List Rule := [
  ⟨475, [⟨3, 0, 110, false⟩, ⟨315, 38, 33, false⟩, ⟨315, 33, 27, false⟩, ⟨354, 34, 10, true⟩, ⟨344, 34, 17, false⟩, ⟨306, 93, 86, false⟩, ⟨306, 75, 92, false⟩, ⟨395, 91, 91, false⟩, ⟨358, 105, 45, false⟩, ⟨344, 28, 11, false⟩, ⟨369, 99, 76, true⟩, ⟨366, 123, 157, true⟩, ⟨358, 102, 24, false⟩, ⟨366, 137, 163, true⟩, ⟨395, 86, 84, false⟩, ⟨354, 37, 20, true⟩, ⟨369, 104, 95, true⟩, ⟨311, 146, 109, false⟩, ⟨401, 132, 103, false⟩, ⟨354, 58, 157, true⟩, ⟨354, 52, 145, true⟩, ⟨383, 163, 19, false⟩, ⟨407, 126, 62, false⟩, ⟨401, 123, 167, true⟩, ⟨401, 137, 149, true⟩, ⟨383, 166, 9, false⟩, ⟨310, 58, 144, true⟩, ⟨367, 49, 59, true⟩, ⟨311, 148, 100, false⟩, ⟨367, 68, 51, true⟩, ⟨401, 121, 106, false⟩, ⟨407, 120, 54, false⟩, ⟨310, 61, 161, true⟩]⟩,
  ⟨476, [⟨2, 24, 74, false⟩, ⟨307, 78, 76, false⟩, ⟨343, 73, 77, false⟩, ⟨354, 76, 8, false⟩, ⟨365, 79, 98, false⟩, ⟨322, 92, 75, false⟩, ⟨373, 23, 53, false⟩, ⟨307, 0, 8, false⟩, ⟨322, 118, 156, false⟩, ⟨354, 1, 76, false⟩, ⟨359, 5, 126, false⟩, ⟨359, 80, 113, false⟩, ⟨397, 87, 135, true⟩, ⟨365, 149, 19, false⟩, ⟨397, 161, 95, true⟩, ⟨343, 146, 57, false⟩, ⟨373, 92, 105, false⟩, ⟨372, 63, 68, false⟩, ⟨400, 19, 38, false⟩, ⟨396, 166, 122, false⟩, ⟨372, 162, 145, false⟩, ⟨402, 84, 74, true⟩, ⟨401, 83, 93, true⟩, ⟨357, 65, 48, true⟩, ⟨400, 28, 69, false⟩, ⟨396, 67, 88, false⟩, ⟨357, 17, 80, true⟩, ⟨362, 62, 144, false⟩, ⟨402, 39, 18, true⟩, ⟨362, 161, 44, false⟩, ⟨367, 165, 5, false⟩, ⟨367, 66, 60, false⟩, ⟨401, 129, 150, true⟩]⟩,
  ⟨478, [⟨412, 76, 76, false⟩]⟩,
  ⟨479, [⟨420, 32, 32, false⟩]⟩
]
theorem Step030_ok : Step030.all valid = true := by decide +kernel

end Mission53.RR.Reduction
