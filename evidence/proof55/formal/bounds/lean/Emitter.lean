/- Specialized from Rudich and Rousseau, lb22_zenodo,
   FullTable_01_Defs.lean. Apache 2.0, see LICENSE.
   The step datatype and the list-to-program emitter are unchanged.
   Matrix entries now use the two booleans instead of ZMod 2.
   See extract.py for the explicit, line-by-line specialization. -/
namespace Cited
local notation "ℕ" => Nat
local notation "ℤ" => Int
abbrev Matrix (α β R : Type) : Type := α → β → R
def Matrix.of {α β R : Type} (f : α → β → R) : Matrix α β R := f
abbrev Bit3x3Matrix := Matrix (Fin 3) (Fin 3) Bool
def reduceInt (w : Int) : Bool := (w % 2) == 1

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

def step_value (s : Step) (A B : Matrix (Fin 3) (Fin 3) Bool)
    (value_at : List Bool) : Bool :=
  match s with
  | .fromA i j => A i j
  | .fromB i j => B i j
  | .add x y => value_at[x]?.getD false ^^ value_at[y]?.getD false
  | .sub x y => value_at[x]?.getD false ^^ value_at[y]?.getD false
  | .scale w x => reduceInt w && value_at[x]?.getD false
  | .mul x y => value_at[x]?.getD false && value_at[y]?.getD false
  | .toC _ _ x => value_at[x]?.getD false

/-- The value of every step of `steps`, in order, on inputs `A` and `B`. -/
def run (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) Bool) : List Bool :=
  steps.foldl (fun value_at s => value_at ++ [step_value s A B value_at]) []

/-- What `steps` leaves in cell `(i, j)`: the value its last `toC i j` step stored there, or zero if it stored nothing. -/
def stored_value (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) Bool)
    (i j : Fin 3) : Bool :=
  (((steps.zip (run steps A B)).filter fun sv =>
      match sv.1 with
      | .toC a b _ => a == i && b == j
      | _ => false).getLast?.map Prod.snd).getD false

/-- The matrix `steps` returns, assembled from what it stored. -/
def program_output (steps : List Step) (A B : Matrix (Fin 3) (Fin 3) Bool) :
    Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun i j => stored_value steps A B i j

abbrev Integer3x3Matrix : Type := Matrix (Fin 3) (Fin 3) ℤ

/-- A decomposition, written as the three matrices `U`, `V`, `W`: `U` weights the first input `A`, `V` the second input `B`, and `W` builds the output.
Entry `k` of the list holds column `k` of `U`, of `V` and of `W`, each column's 9 entries come from the associated unrolled 3x3.
The length of the list is the number of columns. -/
abbrev Decomposition : Type := List (Integer3x3Matrix × Integer3x3Matrix × Integer3x3Matrix)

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

end Cited
