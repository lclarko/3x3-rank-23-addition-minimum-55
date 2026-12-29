module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step031 : List Rule := [
  ⟨481, [⟨253, 32, 72, false⟩, ⟨253, 40, 72, false⟩, ⟨413, 76, 8, false⟩, ⟨413, 77, 12, false⟩, ⟨414, 72, 32, true⟩, ⟨427, 72, 96, false⟩, ⟨427, 72, 99, false⟩, ⟨416, 32, 76, true⟩, ⟨416, 40, 76, true⟩, ⟨284, 76, 76, false⟩, ⟨290, 88, 34, false⟩, ⟨290, 77, 42, false⟩, ⟨290, 72, 0, false⟩, ⟨290, 73, 4, false⟩, ⟨352, 76, 76, false⟩, ⟨290, 72, 1, false⟩, ⟨290, 73, 5, false⟩, ⟨352, 78, 78, false⟩, ⟨354, 88, 78, false⟩, ⟨358, 79, 88, false⟩, ⟨357, 41, 78, true⟩, ⟨357, 76, 78, false⟩, ⟨359, 79, 90, false⟩, ⟨359, 133, 32, true⟩, ⟨367, 76, 76, false⟩, ⟨366, 77, 88, false⟩, ⟨367, 90, 76, false⟩, ⟨367, 76, 78, false⟩, ⟨367, 78, 78, false⟩, ⟨353, 32, 79, false⟩, ⟨353, 33, 77, false⟩, ⟨353, 40, 77, false⟩, ⟨353, 41, 79, false⟩, ⟨372, 78, 76, false⟩, ⟨366, 42, 42, true⟩, ⟨287, 88, 91, false⟩, ⟨353, 76, 40, false⟩, ⟨353, 89, 124, false⟩, ⟨307, 40, 78, true⟩, ⟨312, 126, 40, true⟩, ⟨353, 40, 79, false⟩, ⟨373, 88, 78, false⟩, ⟨437, 76, 76, false⟩, ⟨437, 76, 78, false⟩, ⟨430, 32, 77, true⟩, ⟨430, 33, 77, true⟩, ⟨430, 40, 77, true⟩, ⟨430, 41, 77, true⟩, ⟨433, 32, 32, false⟩, ⟨433, 33, 32, false⟩, ⟨433, 40, 32, false⟩, ⟨433, 41, 32, false⟩, ⟨433, 32, 33, false⟩, ⟨433, 33, 33, false⟩, ⟨433, 40, 33, false⟩, ⟨433, 41, 33, false⟩, ⟨433, 34, 40, false⟩, ⟨433, 35, 40, false⟩, ⟨443, 77, 88, false⟩, ⟨433, 43, 40, false⟩, ⟨433, 42, 40, false⟩, ⟨433, 34, 41, false⟩, ⟨433, 35, 41, false⟩, ⟨433, 43, 41, false⟩, ⟨433, 42, 41, false⟩]⟩
]
theorem Step031_ok : Step031.all valid = true := by decide +kernel

end Mission53.RR.Reduction
