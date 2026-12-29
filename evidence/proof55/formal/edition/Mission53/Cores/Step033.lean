module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step033 : List Rule := [
  ⟨483, [⟨1, 0, 8, false⟩, ⟨416, 76, 72, false⟩, ⟨416, 40, 12, false⟩, ⟨423, 76, 76, false⟩, ⟨426, 88, 40, false⟩, ⟨430, 73, 72, false⟩, ⟨439, 88, 88, false⟩, ⟨431, 73, 73, false⟩, ⟨440, 88, 89, false⟩, ⟨433, 33, 76, false⟩, ⟨441, 35, 76, false⟩, ⟨442, 78, 33, false⟩, ⟨443, 79, 33, false⟩, ⟨433, 41, 88, false⟩, ⟨433, 89, 40, false⟩, ⟨442, 90, 41, false⟩, ⟨434, 85, 13, false⟩, ⟨426, 32, 76, false⟩, ⟨426, 132, 124, false⟩, ⟨426, 40, 88, false⟩, ⟨423, 40, 40, false⟩, ⟨440, 77, 76, true⟩, ⟨444, 91, 79, false⟩, ⟨440, 79, 91, true⟩, ⟨444, 88, 88, false⟩, ⟨434, 9, 73, false⟩, ⟨443, 35, 77, false⟩, ⟨443, 33, 79, true⟩, ⟨445, 35, 79, false⟩, ⟨443, 41, 91, true⟩, ⟨443, 89, 43, true⟩, ⟨434, 13, 85, false⟩, ⟨442, 42, 89, false⟩, ⟨439, 32, 32, false⟩, ⟨439, 132, 132, false⟩, ⟨444, 32, 32, false⟩, ⟨444, 135, 35, false⟩, ⟨439, 40, 40, false⟩, ⟨430, 13, 12, false⟩, ⟨444, 40, 40, false⟩, ⟨440, 41, 40, true⟩, ⟨441, 127, 132, false⟩, ⟨433, 133, 124, false⟩, ⟨445, 127, 135, false⟩, ⟨443, 133, 127, true⟩, ⟨447, 35, 124, false⟩, ⟨447, 33, 88, false⟩, ⟨448, 35, 125, false⟩, ⟨449, 34, 125, false⟩, ⟨440, 32, 33, false⟩, ⟨440, 132, 133, false⟩, ⟨444, 35, 135, false⟩, ⟨444, 132, 132, false⟩, ⟨444, 43, 127, false⟩, ⟨440, 43, 127, true⟩, ⟨440, 40, 41, false⟩, ⟨431, 13, 13, false⟩, ⟨443, 135, 125, false⟩, ⟨434, 109, 97, false⟩, ⟨443, 127, 133, false⟩, ⟨442, 126, 133, false⟩, ⟨449, 32, 32, false⟩, ⟨449, 43, 79, false⟩, ⟨449, 40, 40, false⟩, ⟨448, 33, 91, false⟩]⟩
]
theorem Step033_ok : Step033.all valid = true := by decide +kernel

end Mission53.RR.Reduction
