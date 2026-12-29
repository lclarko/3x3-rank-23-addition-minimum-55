module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step024 : List Rule := [
  ⟨420, [⟨3, 0, 0, false⟩, ⟨253, 32, 32, false⟩, ⟨253, 40, 40, false⟩, ⟨279, 76, 76, false⟩, ⟨279, 76, 77, false⟩, ⟨290, 77, 76, false⟩, ⟨290, 77, 78, false⟩, ⟨290, 88, 88, false⟩, ⟨290, 88, 90, false⟩, ⟨290, 32, 34, false⟩, ⟨290, 33, 34, false⟩, ⟨290, 40, 40, false⟩, ⟨290, 41, 40, false⟩, ⟨300, 32, 34, false⟩, ⟨300, 32, 35, false⟩, ⟨301, 76, 76, false⟩, ⟨301, 76, 78, false⟩, ⟨279, 32, 33, false⟩, ⟨284, 32, 33, false⟩, ⟨301, 40, 40, false⟩, ⟨301, 40, 43, false⟩, ⟨290, 125, 124, false⟩, ⟨290, 124, 126, false⟩, ⟨302, 40, 40, false⟩, ⟨302, 40, 43, false⟩, ⟨290, 132, 134, false⟩, ⟨290, 133, 132, false⟩, ⟨302, 32, 32, false⟩, ⟨302, 32, 35, false⟩, ⟨301, 32, 34, false⟩, ⟨301, 32, 33, false⟩, ⟨279, 40, 40, false⟩, ⟨284, 40, 40, false⟩]⟩,
  ⟨421, [⟨303, 76, 76, false⟩]⟩,
  ⟨422, [⟨285, 76, 76, false⟩]⟩,
  ⟨423, [⟨287, 76, 76, false⟩]⟩,
  ⟨424, [⟨290, 132, 124, false⟩]⟩,
  ⟨425, [⟨289, 76, 76, false⟩]⟩,
  ⟨426, [⟨289, 78, 77, false⟩]⟩,
  ⟨427, [⟨283, 72, 30, false⟩]⟩,
  ⟨428, [⟨253, 72, 76, false⟩]⟩,
  ⟨435, [⟨309, 32, 76, true⟩]⟩,
  ⟨436, [⟨285, 76, 76, false⟩]⟩,
  ⟨437, [⟨285, 76, 89, false⟩]⟩,
  ⟨438, [⟨285, 76, 91, false⟩]⟩,
  ⟨439, [⟨287, 76, 76, false⟩]⟩,
  ⟨440, [⟨287, 88, 91, false⟩]⟩,
  ⟨441, [⟨289, 76, 76, false⟩]⟩,
  ⟨442, [⟨289, 76, 76, false⟩]⟩,
  ⟨443, [⟨352, 90, 132, false⟩]⟩,
  ⟨444, [⟨303, 76, 76, false⟩]⟩,
  ⟨445, [⟨306, 78, 34, false⟩]⟩,
  ⟨446, [⟨320, 76, 76, false⟩]⟩,
  ⟨447, [⟨321, 76, 76, false⟩]⟩,
  ⟨448, [⟨320, 76, 76, false⟩]⟩,
  ⟨449, [⟨322, 88, 88, false⟩]⟩,
  ⟨450, [⟨2, 0, 8, false⟩, ⟨279, 76, 77, false⟩, ⟨280, 73, 77, false⟩, ⟨332, 9, 33, false⟩, ⟨332, 13, 41, false⟩, ⟨352, 86, 15, false⟩, ⟨352, 84, 14, false⟩, ⟨352, 85, 12, false⟩, ⟨352, 75, 9, false⟩, ⟨352, 13, 95, true⟩, ⟨352, 12, 93, true⟩, ⟨352, 12, 85, true⟩, ⟨352, 9, 75, true⟩, ⟨377, 72, 86, false⟩, ⟨378, 72, 84, false⟩, ⟨379, 74, 82, false⟩, ⟨379, 86, 94, false⟩, ⟨320, 9, 9, false⟩, ⟨380, 77, 77, false⟩, ⟨381, 32, 32, false⟩, ⟨382, 77, 77, false⟩, ⟨383, 76, 76, false⟩, ⟨373, 15, 55, false⟩, ⟨383, 77, 77, false⟩, ⟨383, 79, 79, false⟩, ⟨383, 88, 88, false⟩, ⟨373, 11, 51, false⟩, ⟨383, 91, 91, false⟩, ⟨383, 89, 89, false⟩, ⟨380, 88, 88, false⟩, ⟨320, 12, 12, false⟩, ⟨351, 68, 69, false⟩, ⟨382, 88, 88, false⟩]⟩
]
theorem Step024_ok : Step024.all valid = true := by decide +kernel

end Mission53.RR.Reduction
