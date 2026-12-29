import SourceBridge
namespace Cited
open Mission53.RR
/- A nonsymmetric matrix unit. A nonzero input E00 times E01.
   The coefficient list is a single summand, not a complete algorithm. -/
def specimen : Decomposition := [triple (1,2,8)]
def out01 (L : Decomposition) : Bool :=
  program_output (decomposition_to_program L) (mask_matrix 1) (mask_matrix 2) 0 1

theorem right_slot : out01 specimen = true := by
  rw [out01,output]
  decide +kernel

theorem wrong_slot_false : out01 [triple (1,2,2)] = false := by
  rw [out01,output]
  decide +kernel

theorem equal_values : selected[165]? = some (493,21) ∧ selected[166]? = some (494,21) ∧
    wang_table[493]? = some [10] ∧ wang_table[494]? = some [84] := by decide +kernel
end Cited
#print axioms Cited.right_slot
#print axioms Cited.equal_values
