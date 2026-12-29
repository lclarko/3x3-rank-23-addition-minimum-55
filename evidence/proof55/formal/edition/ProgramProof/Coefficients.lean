import ProgramProof.RunWires
/-!
The exact relation to the 729 integer coefficient equations. The argument
works also for arbitrary integer port and gate weights.
-/
namespace Mission53.Run
open AddLB

def Port.coeff (p : Port) (n : Nat) (P : ZSLP) (j : Nat) :=
  p.scale * zval n P p.wire j

theorem wire_unit (n : Nat) (P : ZSLP) (v j : Nat) :
    eval n P (unit j) v = zval n P v j := by
  induction P generalizing v with
  | nil =>
    by_cases hv : v < n <;> simp [eval,unit,zval,hv,eq_comm]
  | cons a P ih =>
    obtain ⟨a,b,c,d⟩ := a
    by_cases hv : v = n + P.length <;> simp only [eval,zval,hv,ite_true,ite_false,ih]

theorem select_unit (p : Port) (n : Nat) (P : ZSLP) (j : Nat) :
    p.get n P (unit j) = p.coeff n P j := by
  rw [Port.get,wire_unit]
  rfl

theorem select_sum (p : Port) (n : Nat) (P : ZSLP) (x : Data) :
    p.get n P x = isum (fun j => x j * p.coeff n P j) n := by
  rw [select_wire n P p x]
  apply congr_sum
  intro j _
  rw [select_unit]

/-- Transpose converts a trace index to its direct output index and conversely. -/
def tr (g : Nat) := 3*(g%3)+g/3

theorem tr_lt {g : Nat} (hg : g < 9) : tr g < 9 := by unfold tr; omega
theorem tr_twice {g : Nat} (hg : g < 9) : tr (tr g) = g := by unfold tr; omega

abbrev Family := Fin 23 → Data

structure Represents (s : Program) (u v w : Family) : Prop where
  A : ∀ t j, j < 9 → (s.A t).coeff 9 s.PA j = u t j
  B : ∀ t j, j < 9 → (s.B t).coeff 9 s.PB j = v t j
  C : ∀ g, g < 9 → ∀ t : Fin 23, (s.C (tr g)).coeff 23 s.PC t.val = w t g

theorem unit_product (a b g : Nat) (ha : a < 9) (hb : b < 9) (hg : g < 9) :
    product (unit a) (unit b) (g%3) (g/3) = if tT a b g then 1 else 0 := by
  have h : ∀ i j k : Fin 9, product (unit i) (unit j) (k.val%3) (k.val/3) =
      if tT i j k then 1 else 0 := by decide +kernel
  exact h ⟨a,ha⟩ ⟨b,hb⟩ ⟨g,hg⟩

theorem evaluate_unit {s : Program} {u v w : Family} (r : Represents s u v w)
    (a b g : Nat) (ha : a < 9) (hb : b < 9) (hg : g < 9) :
    s.output (unit a) (unit b) (g%3) (g/3) =
      isum (fun t => if h : t < 23 then u ⟨t,h⟩ a * v ⟨t,h⟩ b * w ⟨t,h⟩ g else 0) 23 := by
  change (s.C (tr g)).get 23 s.PC _ = _
  rw [select_sum]
  apply congr_sum
  intro t ht
  simp only [Program.products, ht, dite_true, select_unit]
  rw [r.A _ a ha,r.B _ b hb,r.C g hg ⟨t,ht⟩]

/-- Extensional correctness on all integer inputs is equivalent to the
coefficient specification. It suffices to test all 81 pairs of matrix units. -/
theorem correct_iff {s : Program} {u v w : Family} (r : Represents s u v w) :
    Works s ↔ IsDecompZ u v w := by
  rw [basis_tests]
  constructor
  · intro ok a b g ha hb hg
    rw [← evaluate_unit r a b g ha hb hg, ← unit_product a b g ha hb hg]
    exact ok _ _ _ _ ha hb (by omega) (by omega)
  intro h a b i k ha hb hi hk
  let g := 3*k+i
  have hg : g < 9 := by unfold g; omega
  have e := (evaluate_unit r a b g ha hb hg).trans
    ((h a b g ha hb hg).trans (unit_product a b g ha hb hg).symm)
  rwa [show g%3 = i by unfold g;omega,show g/3 = k by unfold g;omega] at e

def Program.U (s : Program) : Family := fun t => (s.A t).coeff 9 s.PA
def Program.V (s : Program) : Family := fun t => (s.B t).coeff 9 s.PB
def Program.W (s : Program) : Family := fun t g => (s.C (tr g)).coeff 23 s.PC t.val

theorem generated (s : Program) : Represents s s.U s.V s.W :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def compile (s : Program) (h : Legal s) (ok : Works s) : BilinAlgZ where
  u := s.U
  v := s.V
  w := s.W
  decomp := (correct_iff (generated s)).mp ok
  PA := s.PA
  PB := s.PB
  PC := s.PC
  hA := ⟨h.wfA, by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,h.portsA t,(s.A t).scale,fun _ _ => rfl⟩⟩
  hB := ⟨h.wfB, by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,h.portsB t,(s.B t).scale,fun _ _ => rfl⟩⟩
  hC := ⟨h.wfC, by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨_,h.portsC _ (tr_lt hg),(s.C (tr g)).scale,?_⟩
    intro t ht
    simp only [rowDZ, ht, dite_true]
    rfl⟩

theorem compile_signed {s : Program} (h : Ordinary s) (ok : Works s) :
    Signed (compile s h.toLegal ok) where
  gatesA := h.gatesA
  gatesB := h.gatesB
  gatesC := h.gatesC
  formsA t := ⟨_,h.portsA t,_,h.signsA t,fun _ _ => rfl⟩
  formsB t := ⟨_,h.portsB t,_,h.signsB t,fun _ _ => rfl⟩
  formsC g hg := by
    refine ⟨_,h.portsC _ (tr_lt hg),_,h.signsC _ (tr_lt hg),?_⟩
    intro t ht
    simp only [rowDZ, ht, dite_true]
    rfl

end Mission53.Run
#print axioms Mission53.Run.correct_iff
#print axioms Mission53.Run.compile_signed
