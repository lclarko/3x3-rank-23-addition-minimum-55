module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step032 : List Rule := [
  ⟨482, [⟨1, 0, 8, false⟩, ⟨415, 32, 72, false⟩, ⟨416, 77, 40, false⟩, ⟨421, 76, 76, false⟩, ⟨422, 77, 42, false⟩, ⟨424, 34, 40, false⟩, ⟨422, 32, 88, true⟩, ⟨424, 42, 42, false⟩, ⟨422, 40, 89, true⟩, ⟨436, 77, 132, false⟩, ⟨438, 76, 132, false⟩, ⟨436, 77, 135, false⟩, ⟨438, 76, 135, false⟩, ⟨438, 76, 40, false⟩, ⟨429, 77, 40, false⟩, ⟨438, 76, 41, false⟩, ⟨429, 77, 41, false⟩, ⟨429, 9, 72, false⟩, ⟨436, 125, 88, true⟩, ⟨436, 133, 89, true⟩, ⟨429, 13, 73, false⟩, ⟨430, 125, 88, true⟩, ⟨430, 133, 89, true⟩, ⟨438, 41, 76, true⟩, ⟨438, 33, 77, true⟩, ⟨444, 78, 76, false⟩, ⟨444, 90, 79, false⟩, ⟨444, 78, 78, false⟩, ⟨444, 90, 77, false⟩, ⟨444, 89, 91, false⟩, ⟨444, 77, 88, false⟩, ⟨444, 89, 89, false⟩, ⟨444, 77, 90, false⟩, ⟨443, 32, 32, false⟩, ⟨443, 33, 32, false⟩, ⟨445, 32, 32, false⟩, ⟨445, 33, 32, false⟩, ⟨443, 33, 33, false⟩, ⟨443, 32, 33, false⟩, ⟨445, 33, 33, false⟩, ⟨445, 32, 33, false⟩, ⟨443, 40, 34, false⟩, ⟨443, 41, 34, false⟩, ⟨445, 40, 34, false⟩, ⟨445, 41, 34, false⟩, ⟨445, 41, 35, false⟩, ⟨445, 40, 35, false⟩, ⟨443, 41, 35, false⟩, ⟨443, 40, 35, false⟩, ⟨443, 34, 40, false⟩, ⟨434, 11, 12, false⟩, ⟨445, 34, 40, false⟩, ⟨443, 35, 40, true⟩, ⟨434, 11, 13, false⟩, ⟨443, 34, 41, false⟩, ⟨443, 35, 41, true⟩, ⟨445, 34, 41, false⟩, ⟨443, 43, 43, true⟩, ⟨445, 42, 43, false⟩, ⟨434, 15, 15, false⟩, ⟨443, 42, 43, false⟩, ⟨443, 42, 42, false⟩, ⟨434, 15, 14, false⟩, ⟨445, 42, 42, false⟩, ⟨443, 43, 42, true⟩]⟩
]
theorem Step032_ok : Step032.all valid = true := by decide +kernel

end Mission53.RR.Reduction
