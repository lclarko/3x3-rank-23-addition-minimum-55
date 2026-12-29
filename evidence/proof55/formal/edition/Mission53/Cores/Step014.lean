module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step014 : List Rule := [
  ⟨307, [⟨1, 0, 72, false⟩, ⟨123, 76, 32, false⟩, ⟨127, 77, 126, false⟩, ⟨164, 78, 76, false⟩, ⟨164, 90, 79, false⟩, ⟨178, 77, 77, false⟩, ⟨178, 89, 78, false⟩, ⟨183, 79, 90, false⟩, ⟨184, 79, 89, false⟩, ⟨211, 60, 49, false⟩, ⟨213, 78, 76, false⟩, ⟨212, 88, 78, false⟩, ⟨214, 90, 78, false⟩, ⟨212, 76, 77, false⟩, ⟨214, 78, 77, false⟩, ⟨213, 90, 79, false⟩, ⟨211, 64, 51, false⟩]⟩,
  ⟨311, [⟨164, 77, 89, false⟩]⟩,
  ⟨313, [⟨147, 8, 8, false⟩]⟩,
  ⟨315, [⟨173, 88, 88, false⟩]⟩,
  ⟨317, [⟨209, 76, 76, false⟩]⟩,
  ⟨318, [⟨175, 79, 88, false⟩]⟩,
  ⟨319, [⟨173, 79, 88, false⟩]⟩,
  ⟨320, [⟨68, 42, 43, false⟩, ⟨68, 34, 35, false⟩, ⟨2, 24, 24, false⟩, ⟨132, 76, 132, false⟩, ⟨132, 76, 40, false⟩, ⟨173, 79, 88, false⟩, ⟨173, 91, 76, false⟩, ⟨196, 77, 76, false⟩, ⟨196, 89, 88, false⟩, ⟨132, 32, 88, true⟩, ⟨132, 40, 76, true⟩, ⟨173, 88, 79, true⟩, ⟨173, 76, 91, true⟩, ⟨196, 76, 77, true⟩, ⟨196, 88, 89, true⟩]⟩,
  ⟨323, [⟨106, 25, 25, false⟩]⟩,
  ⟨324, [⟨182, 41, 78, true⟩]⟩,
  ⟨325, [⟨111, 32, 68, true⟩]⟩,
  ⟨326, [⟨118, 76, 69, false⟩]⟩,
  ⟨327, [⟨105, 76, 72, false⟩]⟩,
  ⟨328, [⟨181, 72, 24, false⟩]⟩,
  ⟨329, [⟨181, 84, 30, false⟩]⟩,
  ⟨330, [⟨162, 76, 32, true⟩]⟩,
  ⟨331, [⟨129, 124, 57, false⟩]⟩,
  ⟨332, [⟨194, 84, 24, false⟩]⟩,
  ⟨333, [⟨230, 76, 88, false⟩]⟩
]
theorem Step014_ok : Step014.all valid = true := by decide +kernel

end Mission53.RR.Reduction
