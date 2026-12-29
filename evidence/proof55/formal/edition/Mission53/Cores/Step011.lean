module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step011 : List Rule := [
  ⟨255, [⟨97, 76, 76, false⟩]⟩,
  ⟨256, [⟨93, 72, 72, false⟩]⟩,
  ⟨257, [⟨100, 76, 76, false⟩]⟩,
  ⟨258, [⟨100, 78, 76, false⟩]⟩,
  ⟨259, [⟨11, 8, 32, false⟩, ⟨11, 9, 32, false⟩, ⟨121, 88, 76, false⟩, ⟨121, 90, 76, false⟩, ⟨121, 90, 77, false⟩, ⟨121, 88, 77, false⟩, ⟨86, 76, 8, false⟩, ⟨45, 40, 76, false⟩, ⟨31, 72, 24, false⟩, ⟨31, 72, 25, false⟩, ⟨45, 40, 77, false⟩, ⟨117, 76, 76, false⟩, ⟨117, 76, 77, false⟩, ⟨111, 32, 72, true⟩, ⟨111, 40, 72, true⟩, ⟨111, 32, 73, true⟩, ⟨111, 40, 73, true⟩]⟩,
  ⟨260, [⟨97, 32, 72, true⟩]⟩,
  ⟨261, [⟨125, 76, 76, false⟩]⟩,
  ⟨262, [⟨96, 76, 72, false⟩]⟩,
  ⟨263, [⟨97, 76, 72, false⟩]⟩,
  ⟨264, [⟨1, 8, 12, false⟩, ⟨100, 76, 72, false⟩, ⟨100, 76, 73, false⟩, ⟨119, 76, 76, false⟩, ⟨119, 77, 76, false⟩, ⟨124, 76, 76, false⟩, ⟨124, 76, 77, false⟩, ⟨126, 76, 76, false⟩, ⟨126, 77, 76, false⟩, ⟨113, 40, 72, true⟩, ⟨129, 40, 72, false⟩, ⟨130, 76, 76, false⟩, ⟨130, 77, 76, false⟩, ⟨129, 40, 73, false⟩, ⟨113, 40, 73, true⟩, ⟨130, 76, 77, false⟩, ⟨130, 77, 77, false⟩]⟩,
  ⟨265, [⟨127, 76, 76, false⟩]⟩,
  ⟨266, [⟨98, 76, 76, true⟩]⟩,
  ⟨267, [⟨2, 24, 24, false⟩, ⟨90, 76, 8, false⟩, ⟨117, 76, 77, false⟩, ⟨111, 32, 76, true⟩, ⟨111, 40, 77, true⟩, ⟨124, 32, 81, false⟩, ⟨109, 40, 73, false⟩, ⟨113, 132, 80, true⟩, ⟨134, 76, 73, false⟩, ⟨140, 33, 72, false⟩, ⟨141, 78, 76, false⟩, ⟨142, 78, 76, false⟩, ⟨142, 90, 77, false⟩, ⟨142, 35, 84, false⟩, ⟨142, 42, 87, false⟩, ⟨143, 34, 86, false⟩, ⟨144, 78, 76, false⟩]⟩,
  ⟨268, [⟨119, 76, 76, false⟩]⟩
]
theorem Step011_ok : Step011.all valid = true := by decide +kernel

end Mission53.RR.Reduction
