module
public import Mission53.Covers
@[expose] public section
namespace Mission53.RR.Reduction
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def Step020 : List Rule := [
  ⟨395, [⟨2, 24, 8, false⟩, ⟨162, 78, 76, false⟩, ⟨182, 79, 29, false⟩, ⟨180, 85, 82, false⟩, ⟨229, 96, 129, false⟩, ⟨173, 9, 76, true⟩, ⟨201, 110, 75, true⟩, ⟨235, 119, 85, true⟩, ⟨175, 80, 17, false⟩, ⟨246, 27, 58, false⟩, ⟨236, 113, 96, false⟩, ⟨214, 153, 63, true⟩, ⟨213, 154, 55, false⟩, ⟨236, 68, 155, true⟩, ⟨236, 159, 15, true⟩, ⟨238, 67, 149, true⟩, ⟨218, 6, 69, false⟩]⟩,
  ⟨396, [⟨3, 0, 118, false⟩, ⟨162, 88, 78, false⟩, ⟨182, 89, 29, false⟩, ⟨162, 72, 72, true⟩, ⟨182, 45, 81, true⟩, ⟨174, 84, 0, false⟩, ⟨174, 12, 76, true⟩, ⟨175, 16, 94, true⟩, ⟨175, 75, 3, false⟩, ⟨246, 82, 148, false⟩, ⟨230, 50, 68, false⟩, ⟨230, 161, 160, false⟩, ⟨246, 164, 87, false⟩, ⟨208, 8, 100, false⟩, ⟨202, 56, 145, false⟩, ⟨227, 57, 63, false⟩, ⟨237, 23, 146, false⟩]⟩,
  ⟨397, [⟨243, 77, 79, false⟩]⟩,
  ⟨398, [⟨1, 72, 72, false⟩, ⟨213, 102, 8, false⟩, ⟨207, 151, 5, false⟩, ⟨207, 22, 156, false⟩, ⟨236, 23, 61, true⟩, ⟨236, 56, 0, false⟩, ⟨213, 119, 69, true⟩, ⟨213, 64, 97, false⟩, ⟨213, 21, 112, true⟩, ⟨233, 69, 151, false⟩, ⟨238, 16, 162, true⟩, ⟨242, 22, 109, false⟩, ⟨239, 13, 113, false⟩, ⟨210, 68, 151, false⟩, ⟨238, 165, 9, false⟩, ⟨242, 103, 5, false⟩, ⟨208, 71, 160, false⟩]⟩,
  ⟨399, [⟨178, 89, 29, false⟩]⟩,
  ⟨400, [⟨243, 77, 10, false⟩]⟩
]
theorem Step020_ok : Step020.all valid = true := by decide +kernel

end Mission53.RR.Reduction
