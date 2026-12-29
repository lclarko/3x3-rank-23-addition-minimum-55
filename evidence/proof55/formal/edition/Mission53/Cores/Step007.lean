module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step007 : List Rule := [
  ⟨157, [⟨14, 100, 8, false⟩, ⟨14, 96, 32, false⟩, ⟨7, 25, 5, true⟩, ⟨32, 76, 76, false⟩, ⟨32, 72, 0, false⟩, ⟨17, 5, 73, false⟩, ⟨17, 6, 87, false⟩]⟩,
  ⟨158, [⟨72, 82, 104, false⟩]⟩,
  ⟨163, [⟨35, 76, 77, false⟩]⟩,
  ⟨165, [⟨82, 78, 76, false⟩]⟩,
  ⟨167, [⟨72, 82, 113, false⟩]⟩,
  ⟨168, [⟨35, 57, 76, true⟩]⟩,
  ⟨169, [⟨72, 13, 29, false⟩]⟩,
  ⟨170, [⟨79, 76, 91, false⟩]⟩,
  ⟨171, [⟨72, 82, 113, false⟩]⟩,
  ⟨172, [⟨64, 8, 8, false⟩]⟩,
  ⟨174, [⟨65, 124, 124, false⟩]⟩,
  ⟨176, [⟨45, 24, 24, false⟩]⟩,
  ⟨177, [⟨45, 24, 24, false⟩]⟩,
  ⟨179, [⟨45, 24, 24, false⟩]⟩,
  ⟨183, [⟨10, 0, 0, false⟩, ⟨10, 1, 7, false⟩, ⟨7, 76, 132, false⟩, ⟨44, 2, 13, true⟩, ⟨44, 7, 14, true⟩, ⟨78, 115, 47, false⟩, ⟨78, 105, 44, false⟩, ⟨62, 13, 1, false⟩, ⟨62, 8, 3, false⟩]⟩,
  ⟨186, [⟨72, 82, 105, false⟩]⟩,
  ⟨187, [⟨82, 53, 153, false⟩]⟩,
  ⟨189, [⟨68, 40, 41, false⟩]⟩,
  ⟨190, [⟨45, 0, 0, false⟩]⟩,
  ⟨191, [⟨74, 74, 2, false⟩]⟩,
  ⟨192, [⟨65, 12, 12, false⟩]⟩,
  ⟨193, [⟨76, 40, 40, false⟩]⟩,
  ⟨197, [⟨45, 0, 2, false⟩]⟩,
  ⟨198, [⟨77, 13, 3, true⟩]⟩,
  ⟨199, [⟨68, 40, 42, false⟩]⟩
]
theorem Step007_ok : Step007.all valid = true := by decide +kernel

end Mission53.RR.Reduction
