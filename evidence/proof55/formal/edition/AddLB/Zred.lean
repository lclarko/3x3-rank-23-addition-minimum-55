module
public import AddLB.Main
/-! # AddLB.Zred: the version over Z, by reduction mod 2

**Model.** An integer vector is a function `Nat → Int` (coordinates `j < n` matter). An integer SLP over `n` unit
inputs has gates `(a, b, c1, c2)` computing `c1 * x_a + c2 * x_b` from two earlier values (stored newest first, as
for `SLP`); each gate is one addition, whatever its integer coefficients. Scalar multiplications are free: a vector
counts as computed if it is an integer multiple of a value (`ZIsVal`). A bilinear algorithm over Z (`BilinAlgZ`) is a
23-term decomposition of `<3,3,3>` over Z together with such programs for the `u_t`, the `v_t` and the 9 outputs.

**Reduction lemma (`reduce_alg`).** Reducing every coefficient mod 2 maps the decomposition to a decomposition over F2
(`isDecomp_red`) and each integer program to an F2 program with no more gates (`zred`: a gate becomes an XOR, a copy,
or the zero vector, the last two without a gate). A target whose reduction is nonzero stays computed (`zred_isVal`);
the reduced `u_t`, `v_t` are nonzero by the rank hypothesis and the reduced outputs are nonzero by lemma (a).

**Theorem (`additionsZ_ge`, `additionsZ_ge_50`).** Under the same two hypotheses, every bilinear algorithm over Z
built on a rank-23 decomposition uses at least `3k + 14` (at `k = 12`: 50) additions. -/
@[expose] public section

namespace AddLB

/-! ## Parity of integers -/

/-- `x mod 2` as a bit -/
def odd (x : Int) : Bool := x % 2 == 1

theorem odd_add (x y : Int) : odd (x + y) = (odd x ^^ odd y) := by
  unfold odd
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy
  · have h : (x + y) % 2 = 0 := by omega
    rw [h, hx, hy]; decide
  · have h : (x + y) % 2 = 1 := by omega
    rw [h, hx, hy]; decide
  · have h : (x + y) % 2 = 1 := by omega
    rw [h, hx, hy]; decide
  · have h : (x + y) % 2 = 0 := by omega
    rw [h, hx, hy]; decide

theorem odd_mul (x y : Int) : odd (x * y) = (odd x && odd y) := by
  unfold odd
  rw [Int.mul_emod]
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    (rw [hx, hy]; decide)

theorem odd_one : odd 1 = true := by decide
theorem odd_zero : odd 0 = false := by decide

/-- integer sum `f 0 + ... + f (n-1)` -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum f n + f n

theorem odd_isum (f : Nat → Int) : ∀ n, odd (isum f n) = xsum (fun t => odd (f t)) n
  | 0 => odd_zero
  | n + 1 => by simp only [isum, xsum, odd_add, odd_isum f n]

/-! ## Reduction of vectors -/

/-- reduction mod 2 of an integer vector with coordinates `j < n`, as an `n`-bit mask -/
def red (n : Nat) (x : Nat → Int) : Nat := bsum (fun j => odd (x j)) n

theorem testBit_red (n : Nat) (x : Nat → Int) (j : Nat) : (red n x).testBit j = (decide (j < n) && odd (x j)) :=
  testBit_bsum _ n j

theorem testBit_ite_zero (b : Bool) (X j : Nat) : (if b then X else 0).testBit j = (b && X.testBit j) := by
  cases b <;> simp

/-- reduction of `c1 * x + c2 * y` -/
theorem red_lin (n : Nat) (c1 c2 : Int) (x y : Nat → Int) :
    red n (fun j => c1 * x j + c2 * y j) = (if odd c1 then red n x else 0) ^^^ (if odd c2 then red n y else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_ite_zero, testBit_ite_zero, testBit_red, testBit_red, testBit_red, odd_add,
    odd_mul, odd_mul]
  cases decide (j < n) <;> cases odd c1 <;> cases odd c2 <;> cases odd (x j) <;> cases odd (y j) <;> rfl

/-- reduction of a scalar multiple -/
theorem red_smul (n : Nat) (c : Int) (y : Nat → Int) : red n (fun j => c * y j) = if odd c then red n y else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_ite_zero, testBit_red, testBit_red, odd_mul]
  cases decide (j < n) <;> cases odd c <;> cases odd (y j) <;> rfl

theorem red_congr {n : Nat} {x y : Nat → Int} (h : ∀ j, j < n → x j = y j) : red n x = red n y :=
  bsum_congr (fun j hj => by rw [h j hj])

/-! ## Decompositions over Z -/

/-- `(u_t, v_t, w_t)_{t<n}` (integer vectors, coordinates `< 9`) is a decomposition of `<3,3,3>` over Z -/
def IsDecompZ {n : Nat} (u v w : Fin n → Nat → Int) : Prop :=
  ∀ α β γ, α < 9 → β < 9 → γ < 9 →
    isum (fun t => if h : t < n then u ⟨t, h⟩ α * v ⟨t, h⟩ β * w ⟨t, h⟩ γ else 0) n = if tT α β γ then 1 else 0

theorem red_lt_512 (x : Nat → Int) : red 9 x < 512 := bsum_lt _ 9

/-- the reduced decomposition is a decomposition over F2 -/
theorem isDecomp_red {n : Nat} {u v w : Fin n → Nat → Int} (h : IsDecompZ u v w) :
    IsDecomp (fun t => red 9 (u t)) (fun t => red 9 (v t)) (fun t => red 9 (w t)) := by
  refine ⟨fun t => ⟨red_lt_512 _, red_lt_512 _, red_lt_512 _⟩, fun α β γ hα hβ hγ => ?_⟩
  have e := congrArg odd (h α β γ hα hβ hγ)
  rw [odd_isum] at e
  have hT : odd (if tT α β γ then 1 else 0) = tT α β γ := by
    cases tT α β γ <;> decide
  rw [hT] at e
  rw [← e]
  apply xsum_congr
  intro t ht
  rw [ofFin_lt _ ht, ofFin_lt _ ht, ofFin_lt _ ht, testBit_red, testBit_red, testBit_red]
  simp only [ht, dite_true, odd_mul, hα, hβ, hγ, decide_true, Bool.true_and]

/-! ## Integer straight-line programs -/

/-- an integer SLP over `n` unit inputs, gates `(a, b, c1, c2)` newest first: the head gate of
`(a, b, c1, c2) :: P` has index `n + P.length` and value `c1 * x_a + c2 * x_b` -/
abbrev ZSLP := List (Nat × Nat × Int × Int)

/-- value of index `v` (an integer vector) -/
def zval (n : Nat) : ZSLP → Nat → Nat → Int
  | [], v => fun j => if v < n ∧ j = v then 1 else 0
  | (a, b, c1, c2) :: P, v =>
    if v = n + P.length then fun j => c1 * zval n P a j + c2 * zval n P b j else zval n P v

/-- well formed: every gate reads two earlier values -/
def ZWF (n : Nat) : ZSLP → Prop
  | [] => True
  | (a, b, _, _) :: P => a < n + P.length ∧ b < n + P.length ∧ ZWF n P

/-- `x` is computed by `P`: an integer multiple of a value (scalar multiplications are free) -/
def ZIsVal (n : Nat) (P : ZSLP) (x : Nat → Int) : Prop :=
  ∃ v, v < n + P.length ∧ ∃ c : Int, ∀ j, j < n → c * zval n P v j = x j

/-- `P` computes the set `S` of integer vectors -/
def ZComputes (n : Nat) (P : ZSLP) (S : (Nat → Int) → Prop) : Prop := ZWF n P ∧ ∀ x, S x → ZIsVal n P x

theorem zval_cons_lt (n a b : Nat) (c1 c2 : Int) (P : ZSLP) {v : Nat} (hv : v < n + P.length) :
    zval n ((a, b, c1, c2) :: P) v = zval n P v := by
  have : v ≠ n + P.length := Nat.ne_of_lt hv
  simp [zval, this]

/-! ## Reduction of programs -/

/-- the F2 operand for the gate `c1 * x_a + c2 * x_b`, given the operands `m` of the earlier values -/
def zstep (n : Nat) (Q : SLP) (m : Nat → Option Nat) (a b : Nat) (c1 c2 : Int) : Option Nat × SLP :=
  xorIn n Q (if odd c1 then m a else none) (if odd c2 then m b else none)

/-- reduction mod 2 of an integer program: the F2 program and, for every index, its operand in the F2 program -/
def zred (n : Nat) : ZSLP → SLP × (Nat → Option Nat)
  | [] => ([], fun v => if v < n then some v else none)
  | (a, b, c1, c2) :: P =>
    ((zstep n (zred n P).1 (zred n P).2 a b c1 c2).2,
      upd (zred n P).2 (n + P.length) (zstep n (zred n P).1 (zred n P).2 a b c1 c2).1)

theorem xorIn_len (p : Nat) (Q : SLP) : ∀ x y, (xorIn p Q x y).2.length ≤ Q.length + 1
  | none, _ => Nat.le_succ _
  | some _, none => Nat.le_succ _
  | some _, some _ => Nat.le_refl _

theorem red_unit (n v : Nat) (hv : v < n) : red n (fun j => if v < n ∧ j = v then 1 else 0) = 2 ^ v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_red, Nat.testBit_two_pow]
  by_cases hi : i = v
  · subst hi
    simp [hv, odd_one]
  · have h1 : ¬ (v < n ∧ i = v) := fun h => hi h.2
    have h2 : ¬ v = i := fun h => hi h.symm
    simp [h1, h2, odd_zero]

theorem valid_ite (p : Nat) (Q : SLP) (b : Bool) (o : Option Nat) (h : Valid p Q o) :
    Valid p Q (if b then o else none) := by
  cases b
  · exact True.intro
  · exact h

theorem ov_ite (p : Nat) (Q : SLP) (b : Bool) (o : Option Nat) :
    ov p Q (if b then o else none) = if b then ov p Q o else 0 := by
  cases b <;> rfl

/-- the reduction is sound: a well-formed F2 program with no more gates, and every index `v` of the integer program
has an operand whose value is the reduction of `zval v` -/
theorem zred_spec (n : Nat) : ∀ P : ZSLP, ZWF n P →
    WF n (zred n P).1 ∧ (∀ v, Valid n (zred n P).1 ((zred n P).2 v)) ∧ (zred n P).1.length ≤ P.length ∧
      ∀ v, v < n + P.length → ov n (zred n P).1 ((zred n P).2 v) = red n (zval n P v)
  | [], _ => by
    refine ⟨True.intro, fun v => ?_, Nat.le_refl _, fun v hv => ?_⟩
    · show Valid n [] (if v < n then some v else none)
      by_cases h : v < n
      · simp only [h, ite_true]; show v < n + 0; omega
      · simp only [h]; exact True.intro
    · have hv' : v < n := by simpa using hv
      show ov n [] (if v < n then some v else none) = red n (zval n [] v)
      simp only [hv', ite_true]
      show val n [] v = red n (fun j => if v < n ∧ j = v then 1 else 0)
      rw [red_unit n v hv', val_input n [] hv']
  | (a, b, c1, c2) :: P, hP => by
    obtain ⟨ha, hb, hP'⟩ := hP
    obtain ⟨hwf, hval, hlen, hov⟩ := zred_spec n P hP'
    have hxa : Valid n (zred n P).1 (if odd c1 then (zred n P).2 a else none) := valid_ite _ _ _ _ (hval a)
    have hxb : Valid n (zred n P).1 (if odd c2 then (zred n P).2 b else none) := valid_ite _ _ _ _ (hval b)
    have hext := xorIn_ext n (zred n P).1 (if odd c1 then (zred n P).2 a else none)
      (if odd c2 then (zred n P).2 b else none)
    refine ⟨xorIn_wf n _ hwf _ _ hxa hxb, fun v => ?_, ?_, fun v hv => ?_⟩
    · show Valid n (zstep n (zred n P).1 (zred n P).2 a b c1 c2).2
        (upd (zred n P).2 (n + P.length) (zstep n (zred n P).1 (zred n P).2 a b c1 c2).1 v)
      by_cases hvh : v = n + P.length
      · rw [hvh, upd_same]
        exact xorIn_valid n _ _ _ hxa hxb
      · rw [upd_ne _ _ hvh]
        exact valid_ext hext (hval v)
    · show (zstep n (zred n P).1 (zred n P).2 a b c1 c2).2.length ≤ P.length + 1
      have := xorIn_len n (zred n P).1 (if odd c1 then (zred n P).2 a else none)
        (if odd c2 then (zred n P).2 b else none)
      unfold zstep
      omega
    · show ov n (zstep n (zred n P).1 (zred n P).2 a b c1 c2).2
        (upd (zred n P).2 (n + P.length) (zstep n (zred n P).1 (zred n P).2 a b c1 c2).1 v) =
          red n (zval n ((a, b, c1, c2) :: P) v)
      by_cases hvh : v = n + P.length
      · rw [hvh, upd_same]
        unfold zstep
        rw [xorIn_ov n _ _ _ hxa hxb, ov_ite, ov_ite, hov a ha, hov b hb]
        have : zval n ((a, b, c1, c2) :: P) (n + P.length) = fun j => c1 * zval n P a j + c2 * zval n P b j := by
          simp [zval]
        rw [this, red_lin]
      · have hv' : v < n + P.length := by
          have : v < n + (P.length + 1) := by simpa using hv
          omega
        unfold zstep
        rw [upd_ne _ _ hvh, ov_ext hext (hval v), hov v hv', zval_cons_lt n a b c1 c2 P hv']

/-- a computed integer vector with nonzero reduction: its reduction is a value of the reduced program -/
theorem zred_isVal {n : Nat} {P : ZSLP} (hP : ZWF n P) {x : Nat → Int} (hx : ZIsVal n P x) (hne : red n x ≠ 0) :
    IsVal n (zred n P).1 (red n x) := by
  obtain ⟨hwf, hval, _, hov⟩ := zred_spec n P hP
  obtain ⟨v, hv, c, hc⟩ := hx
  have hrx : red n x = if odd c then red n (zval n P v) else 0 := by
    rw [← red_smul n c (zval n P v)]
    exact red_congr (fun j hj => (hc j hj).symm)
  cases hcodd : odd c with
  | false =>
    rw [hcodd] at hrx
    exact absurd hrx hne
  | true =>
    have hrx2 : red n x = ov n (zred n P).1 ((zred n P).2 v) := by
      rw [hov v hv]
      simpa [hcodd] using hrx
    rw [hrx2] at hne ⊢
    obtain ⟨idx, hidx⟩ := ov_ne_zero hne
    have hvalid := hval v
    rw [hidx] at hvalid ⊢
    exact isVal_of_ov hvalid

/-! ## Bilinear algorithms over Z -/

/-- row `γ` of the integer decoding matrix (an integer vector over the 23 products) -/
def rowDZ {n : Nat} (w : Fin n → Nat → Int) (γ : Nat) : Nat → Int := fun t => if h : t < n then w ⟨t, h⟩ γ else 0

/-- A bilinear algorithm over Z built on a 23-term decomposition over Z: integer programs computing (up to free scalar
factors) the `u_t`, the `v_t`, and the 9 outputs `C_ik = ∑_t w_t[3k+i] m_t`. -/
structure BilinAlgZ where
  u : Fin 23 → Nat → Int
  v : Fin 23 → Nat → Int
  w : Fin 23 → Nat → Int
  decomp : IsDecompZ u v w
  PA : ZSLP
  PB : ZSLP
  PC : ZSLP
  hA : ZComputes 9 PA (fun x => ∃ t, u t = x)
  hB : ZComputes 9 PB (fun x => ∃ t, v t = x)
  hC : ZComputes 23 PC (fun x => ∃ γ, γ < 9 ∧ rowDZ w γ = x)

/-- the number of additions: the gates of the three integer programs -/
def BilinAlgZ.additions (A : BilinAlgZ) : Nat := A.PA.length + A.PB.length + A.PC.length

theorem red_rowDZ (w : Fin 23 → Nat → Int) {γ : Nat} (hγ : γ < 9) :
    red 23 (rowDZ w γ) = rowD (fun t => red 9 (w t)) γ := by
  unfold rowD
  apply bsum_congr
  intro t ht
  rw [ofFin_lt _ ht, testBit_red]
  simp [rowDZ, ht, hγ]

/-- **The reduction lemma**: if the reduced first and second factors are nonzero, reducing every coefficient mod 2
gives a bilinear algorithm over F2 on the reduced decomposition with no more additions. -/
theorem reduce_alg (A : BilinAlgZ) (hu : ∀ t, red 9 (A.u t) ≠ 0) (hv : ∀ t, red 9 (A.v t) ≠ 0) :
    ∃ B : BilinAlg, (∀ t, B.u t = red 9 (A.u t) ∧ B.v t = red 9 (A.v t) ∧ B.w t = red 9 (A.w t)) ∧
      B.additions ≤ A.additions := by
  have hd := isDecomp_red A.decomp
  obtain ⟨wfA, _, lenA, _⟩ := zred_spec 9 A.PA A.hA.1
  obtain ⟨wfB, _, lenB, _⟩ := zred_spec 9 A.PB A.hB.1
  obtain ⟨wfC, _, lenC, _⟩ := zred_spec 23 A.PC A.hC.1
  refine ⟨⟨fun t => red 9 (A.u t), fun t => red 9 (A.v t), fun t => red 9 (A.w t), hd,
    (zred 9 A.PA).1, (zred 9 A.PB).1, (zred 23 A.PC).1, ⟨wfA, ?_⟩, ⟨wfB, ?_⟩, ⟨wfC, ?_⟩⟩,
    fun t => ⟨rfl, rfl, rfl⟩, ?_⟩
  · rintro x ⟨t, rfl⟩
    exact zred_isVal A.hA.1 (A.hA.2 (A.u t) ⟨t, rfl⟩) (hu t)
  · rintro x ⟨t, rfl⟩
    exact zred_isVal A.hB.1 (A.hB.2 (A.v t) ⟨t, rfl⟩) (hv t)
  · rintro x ⟨γ, hγ, rfl⟩
    have hne : red 23 (rowDZ A.w γ) ≠ 0 := by
      rw [red_rowDZ A.w hγ]
      exact rowD_ne_zero hd hγ
    have := zred_isVal A.hC.1 (A.hC.2 (rowDZ A.w γ) ⟨γ, hγ, rfl⟩) hne
    rwa [red_rowDZ A.w hγ] at this
  · show (zred 9 A.PA).1.length + (zred 9 A.PB).1.length + (zred 23 A.PC).1.length ≤
      A.PA.length + A.PB.length + A.PC.length
    omega

/-- **Main theorem over Z, general level** -/
theorem additionsZ_ge (k : Nat) (hRank : AllFactorsNonzero) (hSide : SideBound k) (A : BilinAlgZ) :
    3 * k + 14 ≤ A.additions := by
  have hd := isDecomp_red A.decomp
  obtain ⟨B, _, hle⟩ := reduce_alg A (fun t => (hRank _ _ _ hd t).1) (fun t => (hRank _ _ _ hd t).2.1)
  exact Nat.le_trans (additions_ge k hRank hSide B) hle

/-- **Main theorem over Z**: if `l(U) ≥ 12` for every rank-23 decomposition over F2, every bilinear algorithm over Z
built on a rank-23 decomposition uses at least 50 additions. -/
theorem additionsZ_ge_50 (hRank : AllFactorsNonzero) (hSide : SideBound 12) (A : BilinAlgZ) : 50 ≤ A.additions :=
  additionsZ_ge 12 hRank hSide A

theorem additionsZ_ge_50_of_rank (h22 : ∀ u v w : Fin 22 → Nat, ¬ IsDecomp u v w) (hSide : SideBound 12)
    (A : BilinAlgZ) : 50 ≤ A.additions :=
  additionsZ_ge 12 (allFactorsNonzero_of_noDecomp22 h22) hSide A

end AddLB
