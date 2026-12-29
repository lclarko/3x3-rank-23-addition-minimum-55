import Checks
namespace Cited
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
/-- Deliberately swap two *equal* point lower bounds' condition bases. -/
def swapped := (wang_table.set 493 [84]).set 494 [10]
example : ([493,494] : List Nat).all (fun i =>
    swapped[i]! == (Mission53.RR.Reduction.row i).basis) = true := by decide +kernel
end Cited
