import Checks
namespace Cited
example : out01 [triple (1,2,2)] = true := by
  rw [out01,output]
  decide +kernel
end Cited
