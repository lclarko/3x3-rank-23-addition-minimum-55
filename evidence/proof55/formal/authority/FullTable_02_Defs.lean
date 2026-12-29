/-
AUDIT SURFACE

These are the definitions the theorems reference.
Start here and go to FullTable_02_Theorems to see what is claimed about them, or start there and come here to check the claims say what they claim.

Self-containment: imports Mathlib, FullTable_01_Defs and the transcribed labels in FullTable_02_Wang only.
-/
import FullTable_01_Defs
import FullTable_02_Wang

open Matrix

namespace FullTable

/-! ## 1. Bits and conditions -/

/-- 3x3 matrices whose entries are bits, added and multiplied mod 2.
The table is about algorithms run on these. -/
abbrev Bit3x3Matrix : Type := Matrix (Fin 3) (Fin 3) (ZMod 2)

/-- `A` meets the condition `x`: the entries of `A` at the cells where `x` has a 1 add up to 0. -/
def MeetsCondition (A x : Bit3x3Matrix) : Prop :=
  ∑ i : Fin 3, ∑ j : Fin 3, x i j * A i j = 0

/-! ## 2. The table's problem -/

/-- The program of `L`, run on bits, returns `A * B` for every `B` and every `A` that meets all the conditions. -/
def IsValidTableDecomposition (conditions : List Bit3x3Matrix) (L : Decomposition) : Prop :=
  ∀ A B : Bit3x3Matrix, (∀ x ∈ conditions, MeetsCondition A x) →
    program_output (decomposition_to_program L) A B = A * B

/-- Some decomposition with at most `n` columns works on bits under the conditions. -/
def TableAtMost (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  ∃ L : Decomposition, IsValidTableDecomposition conditions L ∧ L.length ≤ n

/-- No decomposition with fewer than `n` columns works on bits under the conditions. -/
def TableAtLeast (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  ∀ L : Decomposition, IsValidTableDecomposition conditions L → n ≤ L.length

/-- Both: `n` is the fewest columns a decomposition needs to work on bits under the conditions. -/
def TableExactly (conditions : List Bit3x3Matrix) (n : ℕ) : Prop :=
  TableAtMost conditions n ∧ TableAtLeast conditions n

/-! ## 3. The real problem's bounds -/

/-- Some valid decomposition has at most `n` columns. -/
def DecompositionAtMost (n : ℕ) : Prop :=
  ∃ L : Decomposition, IsValidDecomposition L ∧ L.length ≤ n

/-- No valid decomposition has fewer than `n` columns. -/
def DecompositionAtLeast (n : ℕ) : Prop :=
  ∀ L : Decomposition, IsValidDecomposition L → n ≤ L.length

/-- Some program that works on blocks has at most `n` multiplications. -/
def RecursiveAlgorithmMultiplicationsAtMost (n : ℕ) : Prop :=
  ∃ steps : List Step, DoesMatrixMultiplicationOnBlocks steps ∧ multiplication_count steps ≤ n

/-- No program that works on blocks has fewer than `n` multiplications. -/
def RecursiveAlgorithmMultiplicationsAtLeast (n : ℕ) : Prop :=
  ∀ steps : List Step, DoesMatrixMultiplicationOnBlocks steps → n ≤ multiplication_count steps

/-- Both: `n` is the fewest multiplications a program that works on blocks can use. -/
def RecursiveAlgorithmMultiplicationsOptimalAt (n : ℕ) : Prop :=
  RecursiveAlgorithmMultiplicationsAtMost n ∧ RecursiveAlgorithmMultiplicationsAtLeast n

/-! ## 4. Symmetries -/

/-- `P` has an inverse. -/
def IsInvertible (P : Bit3x3Matrix) : Prop := ∃ P' : Bit3x3Matrix, P * P' = 1

/-- `X` sent to `P * X * Q`, or to `P * Xᵀ * Q` when `transposed` is true. -/
def symmetry_image (P Q : Bit3x3Matrix) (transposed : Bool) (X : Bit3x3Matrix) : Bit3x3Matrix :=
  if transposed then P * Xᵀ * Q else P * X * Q

/-- `X` is the sum of some of the conditions.
The conditions that follow from a list are exactly these, so two lists with the same sums impose the same conditions. -/
def InSpan (conditions : List Bit3x3Matrix) (X : Bit3x3Matrix) : Prop :=
  ∃ picked : List Bit3x3Matrix, picked.Sublist conditions ∧ picked.sum = X

/-- Some symmetry with `P` and `Q` invertible maps the conditions following from `C` exactly onto those following from `C'`. -/
def Equivalent (C C' : List Bit3x3Matrix) : Prop :=
  ∃ P Q : Bit3x3Matrix, ∃ transposed : Bool, IsInvertible P ∧ IsInvertible Q ∧
    ∀ Y, InSpan C' Y ↔ ∃ X, InSpan C X ∧ symmetry_image P Q transposed X = Y

/-! ## 5. The table -/

/-- A 9-bit mask read as a condition: bit `3 * i + j` of `m` is the entry at cell `(i, j)`. -/
def mask_matrix (m : ℕ) : Bit3x3Matrix :=
  Matrix.of fun i j => if m.testBit (3 * i.val + j.val) then 1 else 0

/-- The position of the highest 1 in a nonzero mask. -/
def pivot (m : ℕ) : ℕ := Nat.log2 m

/-- `B` is the reduced basis of the conditions it spans.
Its masks are nonzero, below 512 and increasing, and each mask's pivot is 0 in every other mask.
Every list of conditions spans the same conditions as exactly one such basis, so the basis can stand for them. -/
def IsReducedBasis (B : List ℕ) : Prop :=
  (∀ m ∈ B, 0 < m ∧ m < 512) ∧
  B.Pairwise (· < ·) ∧
  (∀ m ∈ B, ∀ m' ∈ B, m ≠ m' → m'.testBit (pivot m) = false)

/-- `B` comes first in dictionary order among the reduced bases equivalent to it.
It is the one basis the table lists for its class. -/
def IsCanonical (B : List ℕ) : Prop :=
  IsReducedBasis B ∧
  ∀ B' : List ℕ, IsReducedBasis B' → Equivalent (B.map mask_matrix) (B'.map mask_matrix) → B ≤ B'

/-- Every increasing list of numbers below 512, and so every reduced basis. -/
def candidate_bases : List (List ℕ) := (List.range 512).sublists

open Classical in
/-- The canonical bases among the candidates. -/
noncomputable def table_elements : List (List ℕ) :=
  candidate_bases.filter fun B => decide (IsCanonical B)

/-- `B` comes before `B'` in the table: more conditions first, then dictionary order. -/
def comes_before (B B' : List ℕ) : Bool :=
  B'.length < B.length || (B.length == B'.length && decide (B ≤ B'))

/-- The table: its elements, each coming before the next. -/
noncomputable def table : List (List ℕ) :=
  table_elements.mergeSort comes_before

/-- The row of element `i`: the number of conditions in its basis. -/
noncomputable def row_of_element (i : ℕ) : ℕ := (table[i]!).length

end FullTable
