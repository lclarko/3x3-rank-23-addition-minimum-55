module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step023 : List Rule := [
  ⟨410, [⟨88, 76, 76, false⟩, ⟨88, 76, 72, false⟩, ⟨88, 76, 73, false⟩, ⟨88, 76, 8, false⟩, ⟨88, 76, 9, false⟩, ⟨88, 76, 12, false⟩, ⟨88, 76, 13, false⟩, ⟨92, 32, 24, false⟩, ⟨92, 32, 27, false⟩, ⟨92, 32, 28, false⟩, ⟨92, 32, 31, false⟩, ⟨88, 32, 26, false⟩, ⟨88, 40, 26, false⟩, ⟨92, 32, 60, false⟩, ⟨92, 32, 64, false⟩, ⟨88, 76, 26, false⟩, ⟨88, 76, 25, false⟩, ⟨88, 76, 27, false⟩, ⟨248, 32, 32, false⟩, ⟨248, 40, 32, false⟩, ⟨248, 32, 25, false⟩, ⟨248, 40, 25, false⟩, ⟨248, 32, 0, false⟩, ⟨248, 40, 0, false⟩, ⟨248, 32, 1, false⟩, ⟨248, 40, 1, false⟩, ⟨248, 32, 4, false⟩, ⟨248, 40, 4, false⟩, ⟨248, 32, 5, false⟩, ⟨248, 40, 5, false⟩]⟩,
  ⟨411, [⟨251, 76, 76, false⟩]⟩,
  ⟨412, [⟨31, 8, 32, false⟩, ⟨31, 8, 40, false⟩, ⟨31, 12, 32, false⟩, ⟨31, 12, 40, false⟩, ⟨259, 76, 76, false⟩, ⟨259, 76, 78, false⟩, ⟨259, 76, 88, false⟩, ⟨259, 76, 90, false⟩, ⟨248, 76, 32, false⟩, ⟨97, 76, 72, false⟩, ⟨97, 76, 73, false⟩, ⟨123, 76, 90, false⟩, ⟨123, 76, 89, false⟩, ⟨127, 76, 76, false⟩, ⟨127, 76, 79, false⟩, ⟨127, 76, 88, false⟩, ⟨127, 76, 91, false⟩, ⟨127, 76, 77, false⟩, ⟨127, 76, 78, false⟩, ⟨127, 76, 89, false⟩, ⟨127, 76, 90, false⟩, ⟨255, 32, 72, true⟩, ⟨255, 40, 72, true⟩, ⟨255, 32, 73, true⟩, ⟨255, 40, 73, true⟩]⟩,
  ⟨413, [⟨269, 76, 76, false⟩]⟩,
  ⟨414, [⟨251, 76, 76, true⟩]⟩,
  ⟨416, [⟨255, 76, 76, false⟩]⟩,
  ⟨418, [⟨284, 76, 76, false⟩]⟩,
  ⟨419, [⟨290, 76, 76, false⟩]⟩
]
theorem Step023_ok : Step023.all valid = true := by decide +kernel

end Mission53.RR.Reduction
