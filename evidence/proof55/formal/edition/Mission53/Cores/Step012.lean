module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step012 : List Rule := [
  ⟨270, [⟨111, 40, 76, false⟩]⟩,
  ⟨271, [⟨103, 72, 33, false⟩]⟩,
  ⟨272, [⟨122, 32, 80, false⟩]⟩,
  ⟨273, [⟨97, 76, 77, true⟩]⟩,
  ⟨274, [⟨123, 76, 76, false⟩]⟩,
  ⟨275, [⟨123, 76, 91, false⟩]⟩,
  ⟨276, [⟨127, 76, 76, false⟩]⟩,
  ⟨277, [⟨132, 76, 72, false⟩]⟩,
  ⟨278, [⟨127, 77, 78, false⟩]⟩,
  ⟨279, [⟨147, 72, 72, false⟩]⟩,
  ⟨281, [⟨1, 0, 72, false⟩, ⟨111, 32, 8, true⟩, ⟨121, 76, 40, false⟩, ⟨111, 25, 2, true⟩, ⟨121, 73, 27, false⟩, ⟨149, 32, 32, false⟩, ⟨151, 88, 76, false⟩, ⟨153, 77, 77, false⟩, ⟨154, 77, 79, false⟩, ⟨153, 72, 72, false⟩, ⟨154, 72, 84, false⟩, ⟨153, 81, 81, false⟩, ⟨154, 81, 93, false⟩, ⟨153, 73, 73, false⟩, ⟨154, 73, 87, false⟩, ⟨149, 25, 25, false⟩, ⟨151, 75, 73, false⟩]⟩,
  ⟨284, [⟨156, 76, 76, false⟩, ⟨156, 76, 78, false⟩, ⟨156, 77, 77, false⟩, ⟨156, 77, 79, false⟩, ⟨156, 76, 76, true⟩, ⟨156, 78, 76, true⟩, ⟨156, 77, 77, true⟩, ⟨156, 79, 77, true⟩, ⟨150, 32, 32, false⟩, ⟨150, 32, 33, false⟩, ⟨150, 40, 43, false⟩, ⟨150, 40, 42, false⟩, ⟨106, 32, 32, false⟩, ⟨106, 40, 42, false⟩, ⟨96, 76, 76, false⟩, ⟨159, 76, 76, false⟩, ⟨159, 76, 78, false⟩, ⟨159, 88, 91, false⟩, ⟨159, 88, 89, false⟩, ⟨160, 32, 32, false⟩, ⟨160, 32, 33, false⟩, ⟨161, 76, 76, false⟩, ⟨161, 77, 79, false⟩, ⟨161, 77, 77, false⟩, ⟨161, 76, 78, false⟩, ⟨161, 88, 89, false⟩, ⟨161, 89, 90, false⟩, ⟨161, 88, 91, false⟩, ⟨161, 89, 88, false⟩, ⟨160, 40, 43, false⟩, ⟨160, 40, 42, false⟩]⟩,
  ⟨286, [⟨162, 76, 76, false⟩]⟩,
  ⟨288, [⟨161, 88, 76, false⟩]⟩,
  ⟨291, [⟨181, 76, 76, false⟩]⟩,
  ⟨292, [⟨180, 88, 76, false⟩]⟩,
  ⟨293, [⟨162, 76, 76, true⟩]⟩,
  ⟨294, [⟨96, 76, 8, false⟩]⟩,
  ⟨295, [⟨97, 76, 8, false⟩]⟩,
  ⟨297, [⟨178, 78, 76, false⟩]⟩,
  ⟨298, [⟨185, 88, 76, false⟩]⟩,
  ⟨299, [⟨161, 132, 125, false⟩]⟩,
  ⟨300, [⟨147, 72, 72, false⟩]⟩
]
theorem Step012_ok : Step012.all valid = true := by decide +kernel

end Mission53.RR.Reduction
