module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step028 : List Rule := [
  ⟨468, [⟨3, 0, 145, false⟩, ⟨335, 72, 76, false⟩, ⟨335, 73, 89, false⟩, ⟨366, 88, 12, false⟩, ⟨367, 90, 13, false⟩, ⟨306, 81, 81, false⟩, ⟨306, 94, 92, false⟩, ⟨366, 10, 79, true⟩, ⟨367, 11, 77, true⟩, ⟨348, 28, 17, false⟩, ⟨398, 74, 74, false⟩, ⟨370, 100, 86, true⟩, ⟨359, 44, 17, true⟩, ⟨337, 38, 20, false⟩, ⟨396, 81, 81, false⟩, ⟨359, 22, 39, false⟩, ⟨370, 75, 117, false⟩, ⟨307, 65, 66, true⟩, ⟨408, 53, 98, false⟩, ⟨367, 156, 114, true⟩, ⟨367, 107, 154, false⟩, ⟨307, 60, 62, false⟩, ⟨408, 8, 161, false⟩, ⟨402, 106, 59, false⟩, ⟨402, 68, 115, true⟩, ⟨357, 62, 57, false⟩, ⟨401, 60, 62, false⟩, ⟨304, 114, 105, false⟩, ⟨406, 22, 115, false⟩, ⟨401, 65, 66, true⟩, ⟨357, 70, 64, true⟩, ⟨320, 62, 148, false⟩, ⟨374, 64, 63, false⟩]⟩,
  ⟨469, [⟨225, 79, 73, false⟩, ⟨211, 35, 166, false⟩, ⟨181, 79, 148, false⟩, ⟨211, 40, 144, false⟩, ⟨196, 132, 23, false⟩, ⟨162, 56, 91, true⟩, ⟨207, 5, 41, false⟩, ⟨196, 160, 18, true⟩, ⟨162, 138, 106, false⟩, ⟨348, 93, 80, false⟩, ⟨348, 150, 9, false⟩, ⟨339, 22, 57, false⟩, ⟨370, 138, 49, false⟩, ⟨339, 156, 28, false⟩, ⟨336, 0, 8, false⟩, ⟨305, 76, 76, false⟩, ⟨314, 72, 72, false⟩, ⟨321, 73, 75, false⟩, ⟨373, 9, 53, false⟩, ⟨314, 0, 32, false⟩, ⟨305, 24, 8, false⟩, ⟨396, 77, 158, false⟩, ⟨390, 88, 159, false⟩, ⟨362, 87, 101, false⟩, ⟨372, 70, 11, true⟩, ⟨402, 131, 134, true⟩, ⟨321, 4, 156, false⟩, ⟨372, 92, 107, false⟩, ⟨373, 80, 105, false⟩, ⟨402, 86, 165, false⟩, ⟨305, 8, 24, false⟩, ⟨386, 8, 76, false⟩, ⟨321, 56, 22, false⟩, ⟨372, 107, 92, true⟩, ⟨373, 48, 37, false⟩, ⟨402, 165, 86, true⟩, ⟨372, 11, 70, false⟩, ⟨390, 10, 91, false⟩, ⟨362, 158, 29, false⟩, ⟨386, 24, 24, false⟩, ⟨372, 146, 161, false⟩, ⟨408, 9, 162, false⟩, ⟨402, 114, 71, false⟩, ⟨362, 118, 61, false⟩, ⟨372, 161, 146, true⟩, ⟨408, 48, 111, false⟩]⟩
]
theorem Step028_ok : Step028.all valid = true := by decide +kernel

end Mission53.RR.Reduction
