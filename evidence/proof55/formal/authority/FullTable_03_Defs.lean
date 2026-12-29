/-
AUDIT SURFACE

These are the definitions the theorems reference.
Start here and go to FullTable_03_Theorems to see what is claimed about them, or start there and come here to check the claims say what they claim.

Self-containment: imports FullTable_02_Defs only.
-/
import FullTable_02_Defs

namespace FullTable

/-- The conditions of table element `i`: its basis, each mask read as a condition. -/
noncomputable def conditions_of_element (i : ℕ) : List Bit3x3Matrix :=
  (table[i]!).map mask_matrix

end FullTable
