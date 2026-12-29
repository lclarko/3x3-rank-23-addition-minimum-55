import Mission53.Model
/-!
An operational specification. Each port selects a wire and applies its
multiplier. The three programs are evaluated on integers, with no factor
matrices or tensor hypotheses in the definition of correctness.
-/
namespace Mission53.Run
open AddLB
abbrev Data := Nat → Int

def unit (a : Nat) : Data := fun i => if i = a then 1 else 0

/-- Only the first n inputs can be read. The gates are stored newest first. -/
def eval (n : Nat) : ZSLP → Data → Nat → Int
  | [], x, v => if v < n then x v else 0
  | (a,b,c,d) :: P, x, v =>
    if v = n + P.length then c * eval n P x a + d * eval n P x b else eval n P x v

structure Port where
  wire : Nat
  scale : Int

def Port.get (p : Port) (n : Nat) (P : ZSLP) (x : Data) : Int :=
  p.scale * eval n P x p.wire

def Port.legal (p : Port) (n : Nat) (P : ZSLP) : Prop :=
  p.wire < n + P.length

def Port.signed (p : Port) (n : Nat) (P : ZSLP) : Prop :=
  p.legal n P ∧ IsSign p.scale

/-- Each preparation stage selects 23 results. The decoder selects its nine
ordinary output entries in row-major order. No coefficient data are given. -/
structure Program where
  PA : ZSLP
  PB : ZSLP
  PC : ZSLP
  A : Fin 23 → Port
  B : Fin 23 → Port
  C : Nat → Port

def Program.cost (s : Program) := s.PA.length + s.PB.length + s.PC.length

structure Legal (s : Program) : Prop where
  wfA : ZWF 9 s.PA
  wfB : ZWF 9 s.PB
  wfC : ZWF 23 s.PC
  portsA : ∀ t, (s.A t).legal 9 s.PA
  portsB : ∀ t, (s.B t).legal 9 s.PB
  portsC : ∀ e, e < 9 → (s.C e).legal 23 s.PC

structure Ordinary (s : Program) : Prop extends Legal s where
  gatesA : SignedGates s.PA
  gatesB : SignedGates s.PB
  gatesC : SignedGates s.PC
  signsA : ∀ t, IsSign (s.A t).scale
  signsB : ∀ t, IsSign (s.B t).scale
  signsC : ∀ e, e < 9 → IsSign (s.C e).scale

def Program.products (s : Program) (x y : Data) : Data := fun t =>
  if h : t < 23 then
    (s.A ⟨t,h⟩).get 9 s.PA x * (s.B ⟨t,h⟩).get 9 s.PB y
  else 0

def Program.output (s : Program) (x y : Data) (i k : Nat) : Int :=
  (s.C (3*i+k)).get 23 s.PC (s.products x y)

/-- The ordinary entry formula for 3 by 3 integer matrix multiplication. -/
def product (x y : Data) (i k : Nat) : Int :=
  x (3*i) * y k + x (3*i+1) * y (3+k) + x (3*i+2) * y (6+k)

def Works (s : Program) : Prop :=
  ∀ (x y : Data) (i k : Nat), i < 3 → k < 3 → s.output x y i k = product x y i k

def UnitTests (s : Program) : Prop :=
  ∀ (a b i k : Nat), a < 9 → b < 9 → i < 3 → k < 3 →
    s.output (unit a) (unit b) i k = product (unit a) (unit b) i k

theorem congr_sum {n : Nat} {f g : Data} (eq : ∀ j, j < n → f j = g j) : isum f n = isum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum,isum,ih (fun i h => eq i (by omega)),eq n (by omega)]

theorem sum_null (n : Nat) : isum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum,ih,Int.add_zero]

theorem sum_add (f g : Data) (n : Nat) :
    isum f n + isum g n = isum (fun j => f j + g j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum,isum,isum,← ih]
    ac_rfl

theorem sum_move (c : Int) (f : Data) (n : Nat) :
    c * isum f n = isum (fun j => c * f j) n := by
  induction n with
  | zero => exact Int.mul_zero _
  | succ n ih => rw [isum,isum,Int.mul_add,ih]

theorem sum_unit (x : Data) (v n : Nat) :
    isum (fun j => x j * unit j v) n = if v < n then x v else 0 := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [isum,ih]
    by_cases e : v = n
    · subst v
      simp [unit]
    · have eq : v < n+1 ↔ v < n := by omega
      simp [unit,e,eq]

/-- The exact linear extension from the input coordinate vectors. -/
def Expands (n : Nat) (f : Data → Int) :=
  ∀ x, f x = isum (fun j => x j * f (unit j)) n

theorem Expands.null (n : Nat) : Expands n (fun _ => 0) := by
  intro x
  simp only [Int.mul_zero,sum_null]

theorem Expands.read {n v : Nat} (h : v < n) : Expands n (fun x => x v) := by
  intro x
  rw [sum_unit,ite_eq_left h]

theorem Expands.add {n : Nat} {f g : Data → Int} (p : Expands n f) (q : Expands n g) :
    Expands n (fun x => f x + g x) := by
  intro x
  dsimp only
  rw [p x,q x,sum_add]
  apply congr_sum
  intro j _
  rw [Int.mul_add]

theorem Expands.left {n : Nat} {f : Data → Int} (c : Int) (p : Expands n f) :
    Expands n (fun x => c * f x) := by
  intro x
  dsimp only
  rw [p x,sum_move]
  apply congr_sum
  intro j _
  exact Int.mul_left_comm _ _ _

theorem Expands.right {n : Nat} {f : Data → Int} (c : Int) (p : Expands n f) :
    Expands n (fun x => f x * c) := by
  simpa only [Int.mul_comm c] using p.left c

theorem propagate {m n : Nat} {input : Data → Data}
    (h : ∀ j, j < n → Expands m (fun x => input x j)) (P : ZSLP) (v : Nat) :
    Expands m (fun x => eval n P (input x) v) := by
  induction P generalizing v with
  | nil =>
    by_cases hv : v < n
    · simpa only [eval,hv,ite_true] using h v hv
    · simpa only [eval,hv,ite_false] using Expands.null m
  | cons a P ih =>
    obtain ⟨a,b,c,d⟩ := a
    by_cases hv : v = n + P.length
    · simpa only [eval,hv,ite_true] using ((ih a).left c).add ((ih b).left d)
    · simpa only [eval,hv,ite_false] using ih v

theorem selected {m n : Nat} {input : Data → Data}
    (h : ∀ j, j < n → Expands m (fun x => input x j)) (P : ZSLP) (p : Port) :
    Expands m (fun x => p.get n P (input x)) :=
  (propagate h P p.wire).left p.scale

theorem select_wire (n : Nat) (P : ZSLP) (p : Port) :
    Expands n (p.get n P) :=
  selected (input:=id) (fun _ h => Expands.read h) P p

theorem expand_first (s : Program) (y : Data) (i k : Nat) :
    Expands 9 (fun x => s.output x y i k) := by
  apply selected (input:=fun x => s.products x y)
  intro t ht
  simp only [Program.products,ht,dite_true]
  exact (select_wire 9 _ _).right _

theorem expand_second (s : Program) (x : Data) (i k : Nat) :
    Expands 9 (fun y => s.output x y i k) := by
  apply selected (input:=fun y => s.products x y)
  intro t ht
  simp only [Program.products,ht,dite_true]
  exact (select_wire 9 _ _).left _

theorem product_first (y : Data) {i : Nat} (hi : i < 3) (k : Nat) :
    Expands 9 (fun x => product x y i k) := by
  unfold product
  exact (((Expands.read (by omega)).right _).add ((Expands.read (by omega)).right _)).add
    ((Expands.read (by omega)).right _)

theorem product_second (x : Data) (i : Nat) {k : Nat} (hk : k < 3) :
    Expands 9 (fun y => product x y i k) := by
  unfold product
  exact (((Expands.read (by omega)).left _).add ((Expands.read (by omega)).left _)).add
    ((Expands.read (by omega)).left _)

theorem Expands.agree {n : Nat} {f g : Data → Int} (p : Expands n f) (q : Expands n g)
    (x : Data) (same : ∀ i, i < n → f (unit i) = g (unit i)) : f x = g x := by
  rw [p x,q x]
  apply congr_sum
  intro i hi
  rw [same i hi]

theorem basis_tests (s : Program) : Works s ↔ UnitTests s := by
  constructor
  · intro ok a b i k _ _ hi hk
    exact ok _ _ i k hi hk
  intro ok x y i k hi hk
  apply (expand_first s y i k).agree (product_first y hi k) x
  intro a ha
  apply (expand_second s (unit a) i k).agree (product_second (unit a) i hk) y
  exact fun b hb => ok a b i k ha hb hi hk

end Mission53.Run
#print axioms Mission53.Run.basis_tests
