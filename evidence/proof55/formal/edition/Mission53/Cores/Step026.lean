module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step026 : List Rule := [
  ⟨455, [⟨178, 81, 105, false⟩, ⟨181, 61, 155, false⟩, ⟨210, 65, 54, false⟩, ⟨286, 76, 76, false⟩, ⟨296, 79, 27, false⟩, ⟨286, 72, 72, true⟩, ⟨296, 37, 93, true⟩, ⟨332, 13, 47, false⟩, ⟨293, 92, 106, false⟩, ⟨297, 101, 79, true⟩, ⟨293, 109, 75, true⟩, ⟨365, 23, 150, true⟩, ⟨365, 157, 15, false⟩, ⟨348, 155, 63, false⟩, ⟨292, 85, 82, false⟩, ⟨85, 4, 0, false⟩, ⟨85, 2, 3, false⟩, ⟨290, 76, 24, false⟩, ⟨287, 72, 0, false⟩, ⟨353, 82, 161, false⟩, ⟨352, 86, 116, false⟩, ⟨289, 85, 64, false⟩, ⟨287, 8, 76, true⟩, ⟨352, 97, 91, true⟩, ⟨353, 70, 82, true⟩, ⟨289, 6, 75, true⟩, ⟨395, 78, 76, false⟩, ⟨396, 88, 76, false⟩, ⟨395, 72, 84, true⟩, ⟨398, 77, 79, false⟩, ⟨366, 157, 14, false⟩, ⟨388, 8, 88, false⟩, ⟨366, 19, 150, true⟩, ⟨388, 74, 0, false⟩, ⟨358, 101, 12, false⟩, ⟨366, 4, 0, true⟩, ⟨387, 84, 0, false⟩, ⟨368, 107, 146, true⟩, ⟨389, 83, 150, false⟩, ⟨366, 8, 9, false⟩, ⟨387, 8, 78, false⟩, ⟨389, 8, 90, false⟩, ⟨368, 156, 117, false⟩, ⟨322, 97, 5, false⟩, ⟨316, 98, 19, false⟩, ⟨394, 124, 26, false⟩, ⟨394, 40, 120, true⟩]⟩,
  ⟨459, [⟨376, 72, 72, false⟩]⟩,
  ⟨461, [⟨3, 0, 7, false⟩, ⟨329, 8, 32, false⟩, ⟨329, 9, 33, false⟩, ⟨329, 12, 40, false⟩, ⟨329, 13, 41, false⟩, ⟨301, 72, 74, false⟩, ⟨303, 80, 82, false⟩, ⟨328, 80, 93, false⟩, ⟨378, 73, 87, false⟩, ⟨330, 100, 122, false⟩, ⟨388, 74, 72, false⟩, ⟨330, 102, 120, false⟩, ⟨388, 72, 74, false⟩, ⟨366, 20, 80, true⟩, ⟨366, 82, 21, false⟩, ⟨366, 80, 20, false⟩, ⟨366, 21, 82, true⟩, ⟨313, 100, 102, false⟩, ⟨379, 8, 56, false⟩, ⟨389, 132, 132, false⟩, ⟨390, 133, 133, false⟩, ⟨388, 40, 40, false⟩, ⟨388, 41, 41, false⟩, ⟨306, 69, 69, false⟩, ⟨306, 68, 68, false⟩, ⟨358, 162, 54, false⟩, ⟨358, 149, 49, false⟩, ⟨358, 150, 50, false⟩, ⟨358, 161, 53, false⟩, ⟨380, 129, 130, false⟩, ⟨404, 76, 76, false⟩, ⟨380, 130, 129, false⟩, ⟨404, 78, 78, false⟩]⟩,
  ⟨462, [⟨301, 76, 78, false⟩]⟩
]
theorem Step026_ok : Step026.all valid = true := by decide +kernel

end Mission53.RR.Reduction
