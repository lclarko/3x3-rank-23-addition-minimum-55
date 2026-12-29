/-
AUDIT SURFACE

These are the claims this layer makes, and it makes no others.
Read them here and go to FullTable_02_Defs to check the words they are made of say what they appear to say.

Every proof is a bare reference into aux_FullTable_02, which is not audited.
The `#print axioms` line under each theorem is the tripwire: the only admissible output is a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import aux_FullTable_02

namespace FullTable

/-! ## 1. Decompositions and recursive programs have the same bounds -/

/-- **1.** No valid decomposition is shorter than `n` exactly when no program that works on blocks has fewer than `n` multiplications. -/
theorem decomposition_lower_bound_iff_program_lower_bound (n : ℕ) :
    DecompositionAtLeast n ↔ RecursiveAlgorithmMultiplicationsAtLeast n :=
  aux_decomposition_lower_bound_iff_program_lower_bound n

/-- **2.** Some valid decomposition has at most `n` columns exactly when some program that works on blocks has at most `n` multiplications. -/
theorem decomposition_upper_bound_iff_program_upper_bound (n : ℕ) :
    DecompositionAtMost n ↔ RecursiveAlgorithmMultiplicationsAtMost n :=
  aux_decomposition_upper_bound_iff_program_upper_bound n

/-! ## 2. The table and the real problem -/

/-- **3.** Element 495 has no conditions: it is matrix multiplication itself. -/
theorem element_495_has_no_conditions : table[495]? = some [] :=
  aux_element_495_has_no_conditions

/-- **4.** A lower bound for element 495 is a lower bound on every program that works on blocks. -/
theorem element_495_lower_bound_bounds_every_program (n : ℕ) :
    TableAtLeast ((table[495]!).map mask_matrix) n → RecursiveAlgorithmMultiplicationsAtLeast n :=
  aux_element_495_lower_bound_bounds_every_program n

/-- **5.** A lower bound for element 495 and an integer algorithm of the same size make that size optimal for recursive algorithms. -/
theorem element_495_lower_bound_and_decomposition_make_optimal (n : ℕ) :
    TableAtLeast ((table[495]!).map mask_matrix) n ∧ DecompositionAtMost n →
      RecursiveAlgorithmMultiplicationsOptimalAt n :=
  aux_element_495_lower_bound_and_decomposition_make_optimal n

/-! ## 3. The shape of the table's problem -/

/-- **6.** More conditions can only make the problem easier: lower bounds pass to fewer conditions, upper bounds to more. -/
theorem more_conditions_is_easier (C C' : List Bit3x3Matrix) (h : C ⊆ C') (n : ℕ) :
    (TableAtLeast C' n → TableAtLeast C n) ∧ (TableAtMost C n → TableAtMost C' n) :=
  aux_more_conditions_is_easier C C' h n

/-- **7.** Equivalent condition lists have the same bounds. -/
theorem equivalent_conditions_same_bounds (C C' : List Bit3x3Matrix) (h : Equivalent C C')
    (n : ℕ) :
    (TableAtLeast C n ↔ TableAtLeast C' n) ∧ (TableAtMost C n ↔ TableAtMost C' n) :=
  aux_equivalent_conditions_same_bounds C C' h n

/-! ## 4. The table -/

/-- **8.** The table has 496 elements, as Wang's does. -/
theorem table_has_496_elements : table.length = 496 :=
  aux_table_has_496_elements

/-- **9.** The rows, read top to bottom: element 0 is row 9, elements up to 3 are row 8, up to 17 row 7, and so on down to element 495, which is row 0.
Rows 9 to 0 hold 1, 3, 14, 68, 162, 162, 68, 14, 3 and 1 elements. -/
theorem table_rows (i : ℕ) (h : i < 496) :
    row_of_element i =
      if i = 0 then 9
      else if i ≤ 3 then 8
      else if i ≤ 17 then 7
      else if i ≤ 85 then 6
      else if i ≤ 247 then 5
      else if i ≤ 409 then 4
      else if i ≤ 477 then 3
      else if i ≤ 491 then 2
      else if i ≤ 494 then 1
      else 0 :=
  aux_table_rows i h

/-- **10.** Whatever list of conditions is given, it is equivalent to exactly one element of the table. -/
theorem every_condition_list_matches_one_element (conditions : List Bit3x3Matrix) :
    ∃! i : Fin table.length, Equivalent conditions ((table.get i).map mask_matrix) :=
  aux_every_condition_list_matches_one_element conditions

/-- **11.** The table is the campaign's, element for element and in the same order, so every number used elsewhere names the same element here. -/
theorem table_is_the_campaign_table : table = wang_table :=
  aux_table_is_the_campaign_table

end FullTable

#print axioms FullTable.decomposition_lower_bound_iff_program_lower_bound
#print axioms FullTable.decomposition_upper_bound_iff_program_upper_bound
#print axioms FullTable.element_495_has_no_conditions
#print axioms FullTable.element_495_lower_bound_bounds_every_program
#print axioms FullTable.element_495_lower_bound_and_decomposition_make_optimal
#print axioms FullTable.more_conditions_is_easier
#print axioms FullTable.equivalent_conditions_same_bounds
#print axioms FullTable.table_has_496_elements
#print axioms FullTable.table_rows
#print axioms FullTable.every_condition_list_matches_one_element
#print axioms FullTable.table_is_the_campaign_table
