import Mission53.Model

/-! A concrete signed 55-addition program for ordinary 3 by 3 multiplication.
The factors and gates represent the signed circuit printed in the paper.
The following identifies the original canonical certificate.
Source SHA-256: 6e45c3f5a40f81451aab686e42e4385e7880df2ab24f428cbc43726628cb70e4
The 23 products themselves are outside the additive cost. All coefficients of
paid gates are +1 or -1, and all requested output copies have scale +1.
No search result, external evaluator, or unproved certificate is trusted here.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Mission53
namespace Upper
open AddLB

def uRows : List (List Int) := [
  [1, 1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 1, 1, 0, 1, 1, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 1, 0, -1]
]

def u (t : Fin 23) (j : Nat) : Int :=
  (uRows.getD t.val []).getD j 0

def vRows : List (List Int) := [
  [1, 0, 0, -1, 1, 0, 1, 0, 0],
  [1, -1, 0, -1, 1, 0, 1, -1, -1],
  [0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 1, -1, 0, 0],
  [1, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [1, -1, -1, -1, 1, 0, 1, -1, -1],
  [0, 0, 0, 1, -1, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 1, 0, 0]
]

def v (t : Fin 23) (j : Nat) : Int :=
  (vRows.getD t.val []).getD j 0

def directWRows : List (List Int) := [
  [1, 0, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, -1, -1, 0, 0, 1, 0, -1, -1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 1, 0, -1, 1, -1, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0]
]

/-- Trace coordinate `3*k+i` is stored direct-output coordinate `3*i+k`. -/
def w (t : Fin 23) (gamma : Nat) : Int :=
  (directWRows.getD (3 * (gamma % 3) + gamma / 3) []).getD t.val 0

def PA : ZSLP := [
  (18, 3, 1, 1),
  (20, 6, 1, -1),
  (18, 0, 1, -1),
  (17, 5, 1, 1),
  (17, 15, 1, 1),
  (13, 4, 1, 1),
  (12, 6, 1, 1),
  (14, 10, 1, 1),
  (2, 0, -1, 1),
  (2, 1, 1, 1),
  (11, 0, -1, 1),
  (8, 2, 1, 1),
  (7, 6, 1, 1),
  (8, 7, 1, 1)
]

def PAOutputs : List Nat := [18, 12, 9, 3, 19, 10, 6, 4, 0, 15, 1, 21, 4, 11, 5, 5, 8, 13, 20, 14, 22, 3, 16]

def PB : ZSLP := [
  (20, 18, 1, -1),
  (1, 0, -1, 1),
  (18, 2, 1, -1),
  (17, 8, 1, -1),
  (16, 7, 1, -1),
  (11, 1, 1, -1),
  (13, 2, 1, 1),
  (13, 0, -1, 1),
  (12, 5, 1, -1),
  (11, 4, 1, -1),
  (10, 0, -1, 1),
  (9, 6, 1, -1),
  (4, 3, -1, 1)
]

def PBOutputs : List Nat := [11, 18, 6, 2, 6, 14, 15, 5, 19, 10, 5, 12, 4, 17, 7, 8, 8, 9, 13, 21, 0, 1, 16]

def PC : ZSLP := [
  (49, 30, 1, 1),
  (6, 5, 1, 1),
  (47, 31, 1, -1),
  (46, 9, 1, -1),
  (22, 19, -1, 1),
  (2, 26, 1, -1),
  (43, 7, 1, 1),
  (3, 15, 1, 1),
  (41, 12, 1, 1),
  (14, 21, 1, 1),
  (39, 29, 1, -1),
  (4, 20, 1, 1),
  (37, 33, 1, -1),
  (8, 24, -1, 1),
  (35, 33, 1, 1),
  (19, 28, -1, 1),
  (25, 29, 1, 1),
  (32, 31, 1, 1),
  (13, 11, -1, -1),
  (1, 30, -1, 1),
  (16, 26, 1, 1),
  (17, 28, 1, 1),
  (27, 9, 1, 1),
  (0, 12, 1, -1),
  (11, 25, 1, 1),
  (10, 24, -1, 1),
  (23, 5, 1, -1),
  (18, 7, -1, -1)
]

def PCOutputs : List Nat := [34, 36, 38, 40, 42, 44, 45, 48, 50]

/-- All 729 ordinary integer tensor equations, with AddLB's trace third leg. -/
theorem checked_tensor : ∀ α β γ : Fin 9,
    isum (fun t => if h : t < 23 then u ⟨t, h⟩ α.val * v ⟨t, h⟩ β.val * w ⟨t, h⟩ γ.val else 0) 23 =
      if tT α.val β.val γ.val then 1 else 0 := by decide

theorem decomp : IsDecompZ u v w := by
  intro α β γ hα hβ hγ
  exact checked_tensor ⟨α, hα⟩ ⟨β, hβ⟩ ⟨γ, hγ⟩

theorem wfA : ZWF 9 PA := by
  simp only [PA, ZWF]
  decide
theorem wfB : ZWF 9 PB := by
  simp only [PB, ZWF]
  decide
theorem wfC : ZWF 23 PC := by
  simp only [PC, ZWF]
  decide

theorem gatesA : SignedGates PA :=
  ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem gatesB : SignedGates PB :=
  ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem gatesC : SignedGates PC :=
  ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inl rfl, Or.inl rfl, ⟨Or.inr rfl, Or.inl rfl, ⟨Or.inl rfl, Or.inr rfl, ⟨Or.inr rfl, Or.inr rfl, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Input circuit checks use the supplied output indices, without extra gates. -/
theorem checkedA : ∀ t : Fin 23,
    PAOutputs.getD t.val 0 < 9 + PA.length ∧
    ∀ j : Fin 9, zval 9 PA (PAOutputs.getD t.val 0) j.val = u t j.val := by decide

theorem checkedB : ∀ t : Fin 23,
    PBOutputs.getD t.val 0 < 9 + PB.length ∧
    ∀ j : Fin 9, zval 9 PB (PBOutputs.getD t.val 0) j.val = v t j.val := by decide

/-- Trace output `3*k+i` selects stored direct output `3*i+k`. -/
def outputC (g : Nat) : Nat := PCOutputs.getD (3 * (g % 3) + g / 3) 0

theorem checkedC : ∀ g : Fin 9,
    outputC g.val < 23 + PC.length ∧
    ∀ j : Fin 23, zval 23 PC (outputC g.val) j.val = rowDZ w g.val j.val := by decide

theorem formsA (t : Fin 23) : SignedVal 9 PA (u t) := by
  refine ⟨PAOutputs.getD t.val 0, (checkedA t).1, 1, Or.inl rfl, ?_⟩
  intro j hj
  simpa using (checkedA t).2 ⟨j, hj⟩

theorem formsB (t : Fin 23) : SignedVal 9 PB (v t) := by
  refine ⟨PBOutputs.getD t.val 0, (checkedB t).1, 1, Or.inl rfl, ?_⟩
  intro j hj
  simpa using (checkedB t).2 ⟨j, hj⟩

theorem formsC (g : Nat) (hg : g < 9) : SignedVal 23 PC (rowDZ w g) := by
  refine ⟨outputC g, (checkedC ⟨g, hg⟩).1, 1, Or.inl rfl, ?_⟩
  intro j hj
  simpa using (checkedC ⟨g, hg⟩).2 ⟨j, hj⟩

/-- The concrete decomposition and its three exact, well formed circuits. -/
def algorithm : BilinAlgZ where
  u := u
  v := v
  w := w
  decomp := decomp
  PA := PA
  PB := PB
  PC := PC
  hA := ⟨wfA, by
    rintro x ⟨t, rfl⟩
    exact (formsA t).zIsVal⟩
  hB := ⟨wfB, by
    rintro x ⟨t, rfl⟩
    exact (formsB t).zIsVal⟩
  hC := ⟨wfC, by
    rintro x ⟨g, hg, rfl⟩
    exact (formsC g hg).zIsVal⟩

theorem signed : Signed algorithm where
  gatesA := gatesA
  gatesB := gatesB
  gatesC := gatesC
  formsA := formsA
  formsB := formsB
  formsC := formsC

/-- Every paid binary sum or difference is counted; products and signed copies are free. -/
theorem exact_cost : algorithm.PA.length = 14 ∧ algorithm.PB.length = 13 ∧
    algorithm.PC.length = 28 ∧ algorithm.additions = 55 := by decide

end Upper

/-- A fully explicit signed 55-addition integer algorithm exists. -/
theorem upper55 : ∃ A : AddLB.BilinAlgZ, Signed A ∧ A.additions = 55 :=
  ⟨Upper.algorithm, Upper.signed, Upper.exact_cost.2.2.2⟩

#print axioms Upper.decomp
#print axioms Upper.wfA
#print axioms Upper.gatesA
#print axioms Upper.formsA
#print axioms Upper.algorithm
#print axioms Upper.signed
#print axioms Upper.exact_cost
#print axioms upper55
end Mission53
