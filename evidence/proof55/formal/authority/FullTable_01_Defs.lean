/-
AUDIT SURFACE

These are the definitions the theorems reference.
Start here and go to FullTable_01_Theorems to see what is claimed about them, or start there and come here to check the claims say what they claim.

Self-containment: imports Mathlib only.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.List.FinRange

open Matrix

namespace FullTable

/-! ## 1. Programs -/

/-- 3x3 matrices over ℝ: the inputs a program is asked to multiply. -/
abbrev Real3x3Matrix : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- One step of a program.
A step either reads an entry of an input, or combines the values of two earlier steps, or scales one earlier step by an integer.
There is no way to introduce a number other than through `scale`, so every value a program computes is an integer combination of the input entries. -/
inductive Step
  /-- Read the entry of `A` at cell `(i, j)`. -/
  | fromA (i j : Fin 3)
  /-- Read the entry of `B` at cell `(i, j)`. -/
  | fromB (i j : Fin 3)
  /-- The sum of the values at steps `x` and `y`. -/
  | add (x y : ℕ)
  /-- The difference of the values at steps `x` and `y`. -/
  | sub (x y : ℕ)
  /-- The value at step `x` multiplied by the integer `w`. -/
  | scale (w : ℤ) (x : ℕ)
  /-- The product of the values at steps `x` and `y`. -/
  | mul (x y : ℕ)
  /-- Store the value at step `x` into cell `(i, j)` of the output. -/
  | toC (i j : Fin 3) (x : ℕ)

/-- The value of one step, given the inputs and the values of the steps already run.
Values can be numbers or matrices: anything that can be added, subtracted and multiplied.
A reference to a step that has not run yet reads as zero. -/
def step_value {R : Type} [Ring R] (s : Step) (A B : Matrix (Fin 3) (Fin 3) R)
    (value_at : List R) : R :=
  match s with
  | .fromA i j => A i j
  | .fromB i j => B i j
  | .add x y => value_at[x]?.getD 0 + value_at[y]?.getD 0
  | .sub x y => value_at[x]?.getD 0 - value_at[y]?.getD 0
  | .scale w x => (w : R) * value_at[x]?.getD 0
  | .mul x y => value_at[x]?.getD 0 * value_at[y]?.getD 0
  | .toC _ _ x => value_at[x]?.getD 0

/-- The value of every step of `steps`, in order, on inputs `A` and `B`. -/
def run {R : Type} [Ring R] (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) R) : List R :=
  steps.foldl (fun value_at s => value_at ++ [step_value s A B value_at]) []

/-- What `steps` leaves in cell `(i, j)`: the value its last `toC i j` step stored there, or zero if it stored nothing. -/
def stored_value {R : Type} [Ring R] (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) : R :=
  (((steps.zip (run steps A B)).filter fun sv =>
      match sv.1 with
      | .toC a b _ => a == i && b == j
      | _ => false).getLast?.map Prod.snd).getD 0

/-- The matrix `steps` returns, assembled from what it stored. -/
def program_output {R : Type} [Ring R] (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => stored_value steps A B i j

/-- How many steps of `steps` multiply two computed values. -/
def multiplication_count (steps : List Step) : ℕ :=
  (steps.filter fun s => match s with | .mul _ _ => true | _ => false).length

/-- How many steps of `steps` add or subtract two computed values. -/
def addition_count (steps : List Step) : ℕ :=
  (steps.filter fun s => match s with | .add _ _ => true | .sub _ _ => true | _ => false).length

/-- How many steps of `steps` scale a computed value by an integer. -/
def scaling_count (steps : List Step) : ℕ :=
  (steps.filter fun s => match s with | .scale _ _ => true | _ => false).length

/-- `steps` returns the matrix product on every pair of real inputs. -/
def DoesMatrixMultiplication (steps : List Step) : Prop :=
  ∀ A B : Real3x3Matrix, program_output steps A B = A * B

/-! ## 2. Decompositions -/

/-- 3x3 matrices over ℤ: the weights a decomposition is built from. -/
abbrev Integer3x3Matrix : Type := Matrix (Fin 3) (Fin 3) ℤ

/-- A decomposition, written as the three matrices `U`, `V`, `W`: `U` weights the first input `A`, `V` the second input `B`, and `W` builds the output.
Entry `k` of the list holds column `k` of `U`, of `V` and of `W`, each column's 9 entries come from the associated unrolled 3x3.
The length of the list is the number of columns. -/
abbrev Decomposition : Type := List (Integer3x3Matrix × Integer3x3Matrix × Integer3x3Matrix)

/-- An integer matrix read as a real one. -/
def integer_to_real (a : Integer3x3Matrix) : Real3x3Matrix :=
  Matrix.of fun i j => ((a i j : ℤ) : ℝ)

/-- The one real number a term reads off `A`: `A`'s entries weighted by `weights` and summed. -/
def weighted_sum (weights : Integer3x3Matrix) (A : Real3x3Matrix) : ℝ :=
  ∑ p : Fin 3 × Fin 3, ((weights p.1 p.2 : ℤ) : ℝ) * A p.1 p.2

/-- The first way to compute: each term multiplies its two weighted sums and scales its third matrix by the result. -/
def matrix_computed_by_decomposition (L : Decomposition) (A B : Real3x3Matrix) : Real3x3Matrix :=
  match L with
  | [] => 0
  | (a, b, c) :: rest =>
      (weighted_sum a A * weighted_sum b B) • integer_to_real c
        + matrix_computed_by_decomposition rest A B

/-- `L` computes the matrix product on every pair of real inputs. -/
def IsValidDecomposition (L : Decomposition) : Prop :=
  ∀ A B : Real3x3Matrix, matrix_computed_by_decomposition L A B = A * B

/-! ## 3. A decomposition as a program -/

/-- The step that read `A`'s cell `(i, j)`. -/
def a_read (i j : Fin 3) : ℕ := 3 * i.val + j.val

/-- The step that read `B`'s cell `(i, j)`. -/
def b_read (i j : Fin 3) : ℕ := 9 + 3 * i.val + j.val

/-- The step holding zero, which every running total starts from. -/
def zero_step : ℕ := 18

/-- Reads of all nine entries of `A`, then all nine of `B`, then a zero.
Every program below starts from these, which is what fixes `a_read`, `b_read` and `zero_step`. -/
def opening_steps : List Step :=
  (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => Step.fromA i j))
    ++ (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => Step.fromB i j))
    ++ [Step.sub 0 0]

/-- Append steps adding `w * (value at src)` to a running total, one `(w, src)` at a time.
Returns the steps and the one holding the final total, so no block has to know where it sits. -/
def emit_weighted_sum (steps : List Step) (weights : List (ℤ × ℕ)) (total : ℕ) :
    List Step × ℕ :=
  match weights with
  | [] => (steps, total)
  | (w, src) :: rest =>
      let scaled_at := steps.length
      let summed_at := steps.length + 1
      emit_weighted_sum (steps ++ [Step.scale w src, Step.add total scaled_at]) rest summed_at

/-- The nine entries of `m`, each paired with the step holding the input entry it weights. -/
def weights_against (m : Integer3x3Matrix) (read : Fin 3 → Fin 3 → ℕ) : List (ℤ × ℕ) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => (m i j, read i j)

/-- Append one column's steps: its combination of `A`, its combination of `B`, and the one multiplication.
Returns the steps and the one holding that column's product. -/
def emit_column (steps : List Step) (a b : Integer3x3Matrix) : List Step × ℕ :=
  let (steps, a_total) := emit_weighted_sum steps (weights_against a a_read) zero_step
  let (steps, b_total) := emit_weighted_sum steps (weights_against b b_read) zero_step
  (steps ++ [Step.mul a_total b_total], steps.length)

/-- Append every column's steps, in order.
Returns the steps and the list of steps holding the products, one per column. -/
def emit_columns (steps : List Step) (L : Decomposition) : List Step × List ℕ :=
  match L with
  | [] => (steps, [])
  | (a, b, _) :: rest =>
      let (steps, product_at) := emit_column steps a b
      let (steps, later) := emit_columns steps rest
      (steps, product_at :: later)

/-- Each column's weight at cell `(i, j)`, paired with the step holding that column's product. -/
def weights_into_cell (L : Decomposition) (products : List ℕ) (i j : Fin 3) : List (ℤ × ℕ) :=
  (L.map fun column => column.2.2 i j).zip products

/-- Append the steps for one output cell: combine the products it needs, then store the total. -/
def emit_cell (steps : List Step) (L : Decomposition) (products : List ℕ) (i j : Fin 3) :
    List Step :=
  let (steps, total) := emit_weighted_sum steps (weights_into_cell L products i j) zero_step
  steps ++ [Step.toC i j total]

/-- Append the steps for every output cell. -/
def emit_cells (steps : List Step) (L : Decomposition) (products : List ℕ)
    (cells : List (Fin 3 × Fin 3)) : List Step :=
  match cells with
  | [] => steps
  | (i, j) :: rest => emit_cells (emit_cell steps L products i j) L products rest

/-- The nine output cells. -/
def all_cells : List (Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => (i, j)

/-- The second way to compute: the program `L` turns into.
Read the inputs, run one column at a time to its single multiplication, then build each output cell out of the products. -/
def decomposition_to_program (L : Decomposition) : List Step :=
  let (steps, products) := emit_columns opening_steps L
  emit_cells steps L products all_cells

/-! ## 4. Decompositions at other sizes -/

/-- `m` by `m` matrices over ℤ: the weights of a decomposition for `m` by `m` matrices.
At `m = 3` this is `Integer3x3Matrix`. -/
abbrev IntegerMatrixOfSize (m : ℕ) : Type := Matrix (Fin m) (Fin m) ℤ

/-- A decomposition for `m` by `m` matrices, one column per multiplication, exactly as at 3x3. -/
abbrev DecompositionOfSize (m : ℕ) : Type :=
  List (IntegerMatrixOfSize m × IntegerMatrixOfSize m × IntegerMatrixOfSize m)

/-- An integer matrix of size `m` read as a real one. -/
def integer_to_real_of_size {m : ℕ} (a : IntegerMatrixOfSize m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ((a i j : ℤ) : ℝ)

/-- The one real number a column reads off `A`, at size `m`. -/
def weighted_sum_of_size {m : ℕ} (weights : IntegerMatrixOfSize m)
    (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ p : Fin m × Fin m, ((weights p.1 p.2 : ℤ) : ℝ) * A p.1 p.2

/-- What a decomposition of size `m` computes, exactly as at 3x3. -/
def matrix_computed_of_size {m : ℕ} (L : DecompositionOfSize m)
    (A B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  match L with
  | [] => 0
  | (a, b, c) :: rest =>
      (weighted_sum_of_size a A * weighted_sum_of_size b B) • integer_to_real_of_size c
        + matrix_computed_of_size rest A B

/-- `L` computes the product of `m` by `m` matrices on every pair of inputs. -/
def IsValidDecompositionOfSize {m : ℕ} (L : DecompositionOfSize m) : Prop :=
  ∀ A B : Matrix (Fin m) (Fin m) ℝ, matrix_computed_of_size L A B = A * B

/-! ## 5. Programs whose values are matrices -/

/-- An `m` by `m` matrix of real numbers: one value of a program run on blocks. -/
abbrev Block (m : ℕ) : Type := Matrix (Fin m) (Fin m) ℝ

/-- A 3x3 grid of blocks: one input to a program run on blocks. -/
abbrev BlockGrid (m : ℕ) : Type := Matrix (Fin 3) (Fin 3) (Block m)

/-- `steps`, run with blocks as its values, returns the product whatever size the blocks are.
This is what it takes to be usable recursively: each level of the recursion hands the program bigger blocks. -/
def DoesMatrixMultiplicationOnBlocks (steps : List Step) : Prop :=
  ∀ m : ℕ, ∀ A B : BlockGrid m, program_output steps A B = A * B

end FullTable
