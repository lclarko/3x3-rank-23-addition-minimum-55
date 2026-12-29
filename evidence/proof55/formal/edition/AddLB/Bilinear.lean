module
public import AddLB.Transpose
/-! # AddLB.Bilinear: decompositions of `<3,3,3>` over F2 and bilinear algorithms

Index conventions (those of the rank-23 release and of the brief): a factor `u` has coordinate `3i+j` for `a_ij`,
`v` has `3j+k` for `b_jk`, `w` has `3k+i` for `c_ki`; the tensor is `T[3i+j, 3j+k, 3k+i] = 1` (`i j k < 3`), all other
entries `0`. Factors are 9-bit masks.

* `IsDecomp u v w` (`u v w : Fin n → Nat`): `∑_t u_t ⊗ v_t ⊗ w_t = T` over F2.
* `isDecomp_cyc`: `(u, v, w)` a decomposition ⟹ `(v, w, u)` a decomposition (`T` is invariant under the cyclic shift
  of the three index pairs, `tT_cyc`).
* `rowD w γ`: row `γ = 3k+i` of the decoding matrix `D` (`D[γ][t] = w_t[γ]`), a mask over the `n` products; output
  `C_ik = ∑_t w_t[3k+i] m_t` is the linear form `rowD w (3k+i)` in the products. Column `t` of `D` is `w_t`
  (`colOf_rowD`).
* `rowD_ne_zero` (lemma (a), rows): every row of `D` is nonzero, by the decomposition equation.
* `colOf_rowD_ne_zero` (lemma (a), columns): the columns of `D` are the `w_t`, nonzero when the factors are.
* `allFactorsNonzero_of_noDecomp22`: if there is no 22-term decomposition over F2 (rank 23 is optimal), then in every
  23-term decomposition all factors are nonzero (a zero factor leaves a 22-term decomposition). -/
@[expose] public section

namespace AddLB

/-! ## The tensor -/

/-- the matrix multiplication tensor `<3,3,3>` on 9-bit coordinates -/
def tT (a b c : Nat) : Bool :=
  decide (a < 9) && decide (b < 9) && decide (c < 9) &&
    (a % 3 == b / 3) && (b % 3 == c / 3) && (c % 3 == a / 3)

/-- `tT` is the tensor of the brief: `T[3i+j, 3j+k, 3k+i] = 1` and all other entries are `0` -/
theorem tT_spec (a b c : Nat) :
    tT a b c = true ↔ ∃ i j k, i < 3 ∧ j < 3 ∧ k < 3 ∧ a = 3 * i + j ∧ b = 3 * j + k ∧ c = 3 * k + i := by
  constructor
  · intro h
    simp [tT] at h
    refine ⟨a / 3, a % 3, b % 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, hi, hj, hk, rfl, rfl, rfl⟩
    simp [tT]
    omega

/-- cyclic invariance `T[a, b, c] = T[b, c, a]` -/
theorem tT_cyc (a b c : Nat) : tT a b c = tT b c a := by
  unfold tT
  cases decide (a < 9) <;> cases decide (b < 9) <;> cases decide (c < 9) <;>
    cases (a % 3 == b / 3) <;> cases (b % 3 == c / 3) <;> cases (c % 3 == a / 3) <;> rfl

/-- for every output coordinate `γ = 3k+i` there is an entry `T[3i+0, 3*0+k, γ] = 1` -/
theorem tT_witness : ∀ γ, γ < 9 → tT (3 * (γ % 3)) (γ / 3) γ = true := by decide

/-! ## Decompositions -/

/-- a family on `Fin n`, extended by `0` -/
def ofFin {n : Nat} (f : Fin n → Nat) (t : Nat) : Nat := if h : t < n then f ⟨t, h⟩ else 0

theorem ofFin_lt {n : Nat} (f : Fin n → Nat) {t : Nat} (h : t < n) : ofFin f t = f ⟨t, h⟩ := by
  simp [ofFin, h]

/-- `(u_t, v_t, w_t)_{t<n}` is a decomposition of `<3,3,3>` over F2: the factors are 9-bit masks and
`∑_t u_t[α] v_t[β] w_t[γ] = T[α, β, γ]` over F2 for all `α β γ < 9` -/
def IsDecomp {n : Nat} (u v w : Fin n → Nat) : Prop :=
  (∀ t, u t < 512 ∧ v t < 512 ∧ w t < 512) ∧
  ∀ α β γ, α < 9 → β < 9 → γ < 9 →
    xsum (fun t => (ofFin u t).testBit α && (ofFin v t).testBit β && (ofFin w t).testBit γ) n = tT α β γ

/-- **Cyclic symmetry** (lemma (d)): `(u, v, w)` a decomposition ⟹ `(v, w, u)` a decomposition -/
theorem isDecomp_cyc {n : Nat} {u v w : Fin n → Nat} (h : IsDecomp u v w) : IsDecomp v w u := by
  refine ⟨fun t => ⟨(h.1 t).2.1, (h.1 t).2.2, (h.1 t).1⟩, fun α β γ hα hβ hγ => ?_⟩
  have e := h.2 γ α β hγ hα hβ
  have hrot : tT γ α β = tT α β γ := by rw [tT_cyc α β γ, tT_cyc β γ α]
  rw [← hrot, ← e]
  apply xsum_congr
  intro t _
  cases (ofFin u t).testBit γ <;> cases (ofFin v t).testBit α <;> cases (ofFin w t).testBit β <;> rfl

/-! ## The decoding matrix -/

/-- row `γ` of the decoding matrix: the mask over the `n` products with bit `t` = `w_t[γ]` -/
def rowD {n : Nat} (w : Fin n → Nat) (γ : Nat) : Nat := bsum (fun t => (ofFin w t).testBit γ) n

/-- the columns of the decoding matrix are the factors `w_t` -/
theorem colOf_rowD {n : Nat} (w : Fin n → Nat) (hw : ∀ t, w t < 512) (t : Fin n) : colOf 9 (rowD w) t.val = w t := by
  unfold colOf rowD
  have : ∀ γ, γ < 9 → (bsum (fun t' => (ofFin w t').testBit γ) n).testBit t.val = (w t).testBit γ := by
    intro γ _
    rw [testBit_bsum, ofFin_lt w t.isLt]
    simp
  rw [bsum_congr this]
  exact bsum_testBit (hw t)

/-- **Lemma (a), rows**: every row of the decoding matrix is nonzero -/
theorem rowD_ne_zero {n : Nat} {u v w : Fin n → Nat} (h : IsDecomp u v w) {γ : Nat} (hγ : γ < 9) : rowD w γ ≠ 0 := by
  have e := h.2 (3 * (γ % 3)) (γ / 3) γ (by omega) (by omega) hγ
  rw [tT_witness γ hγ] at e
  obtain ⟨t, ht, hterm⟩ := exists_of_xsum e
  have hw : (ofFin w t).testBit γ = true := by
    revert hterm
    cases (ofFin u t).testBit (3 * (γ % 3)) <;> cases (ofFin v t).testBit (γ / 3) <;> simp
  exact bsum_ne_zero_of ht hw

/-- **Lemma (a), columns**: the columns of the decoding matrix are nonzero when the factors `w_t` are -/
theorem colOf_rowD_ne_zero {n : Nat} {u v w : Fin n → Nat} (h : IsDecomp u v w) (hw : ∀ t, w t ≠ 0)
    {j : Nat} (hj : j < n) : colOf 9 (rowD w) j ≠ 0 := by
  have := colOf_rowD w (fun t => (h.1 t).2.2) ⟨j, hj⟩
  simp only at this
  rw [this]
  exact hw ⟨j, hj⟩

/-! ## Rank 23 and nonzero factors -/

/-- the hypothesis from the rank-23 release, in the form used here: in every 23-term decomposition over F2 all
factors are nonzero -/
def AllFactorsNonzero : Prop := ∀ u v w : Fin 23 → Nat, IsDecomp u v w → ∀ t, u t ≠ 0 ∧ v t ≠ 0 ∧ w t ≠ 0

/-- by cyclic symmetry it is enough that the first factors are nonzero -/
theorem allFactorsNonzero_of_first (h : ∀ u v w : Fin 23 → Nat, IsDecomp u v w → ∀ t, u t ≠ 0) :
    AllFactorsNonzero := by
  intro u v w hd t
  exact ⟨h u v w hd t, h v w u (isDecomp_cyc hd) t, h w u v (isDecomp_cyc (isDecomp_cyc hd)) t⟩

/-- dropping a `false` term from a parity -/
theorem xsum_skip (f : Nat → Bool) : ∀ (n t0 : Nat), t0 < n + 1 → f t0 = false →
    xsum f (n + 1) = xsum (fun s => f (if s < t0 then s else s + 1)) n
  | 0, t0, ht, hf => by
    have : t0 = 0 := by omega
    subst this
    simp [xsum, hf]
  | n + 1, t0, ht, hf => by
    by_cases hlt : t0 < n + 1
    · have ih := xsum_skip f n t0 hlt hf
      show xor (xsum f (n + 1)) (f (n + 1)) = xor (xsum _ n) (f (if n < t0 then n else n + 1))
      rw [ih]
      have : ¬ n < t0 := by omega
      simp [this]
    · have heq : t0 = n + 1 := by omega
      subst heq
      show xor (xsum f (n + 1)) (f (n + 1)) = xor (xsum _ n) (f (if n < n + 1 then n else n + 1))
      rw [hf]
      simp only [Bool.xor_false, Nat.lt_succ_self, ite_true]
      show xor (xsum f n) (f n) = xor (xsum _ n) (f n)
      congr 1
      apply xsum_congr
      intro s hs
      have : s < n + 1 := by omega
      simp [this]

/-- **The link to rank 23**: if no 22-term decomposition of `<3,3,3>` over F2 exists, then in every 23-term
decomposition all factors are nonzero. -/
theorem allFactorsNonzero_of_noDecomp22 (h22 : ∀ u v w : Fin 22 → Nat, ¬ IsDecomp u v w) : AllFactorsNonzero := by
  intro u v w hd t0
  -- the term map `Fin 22 → Fin 23` skipping `t0`
  let sk : Fin 22 → Fin 23 := fun s => ⟨if s.val < t0.val then s.val else s.val + 1, by
    have := s.isLt; split <;> omega⟩
  have hsk : ∀ (f : Fin 23 → Nat) (s : Nat), s < 22 →
      ofFin (fun s' : Fin 22 => f (sk s')) s = ofFin f (if s < t0.val then s else s + 1) := by
    intro f s hs
    rw [ofFin_lt _ hs, ofFin_lt f (by split <;> omega)]
  have drop : ∀ α β γ, α < 9 → β < 9 → γ < 9 →
      ((ofFin u t0.val).testBit α && (ofFin v t0.val).testBit β && (ofFin w t0.val).testBit γ) = false →
      xsum (fun t => (ofFin (fun s => u (sk s)) t).testBit α && (ofFin (fun s => v (sk s)) t).testBit β &&
        (ofFin (fun s => w (sk s)) t).testBit γ) 22 = tT α β γ := by
    intro α β γ hα hβ hγ hz
    rw [← hd.2 α β γ hα hβ hγ, xsum_skip _ 22 t0.val t0.isLt hz]
    apply xsum_congr
    intro s hs
    rw [hsk u s hs, hsk v s hs, hsk w s hs]
  have mk : ∀ (hz : ∀ α β γ, ((ofFin u t0.val).testBit α && (ofFin v t0.val).testBit β &&
      (ofFin w t0.val).testBit γ) = false), False := by
    intro hz
    apply h22 (fun s => u (sk s)) (fun s => v (sk s)) (fun s => w (sk s))
    exact ⟨fun s => hd.1 (sk s), fun α β γ hα hβ hγ => drop α β γ hα hβ hγ (hz α β γ)⟩
  have hu0 : ofFin u t0.val = u t0 := ofFin_lt u t0.isLt
  have hv0 : ofFin v t0.val = v t0 := ofFin_lt v t0.isLt
  have hw0 : ofFin w t0.val = w t0 := ofFin_lt w t0.isLt
  refine ⟨fun h0 => mk fun α β γ => ?_, fun h0 => mk fun α β γ => ?_, fun h0 => mk fun α β γ => ?_⟩
  · rw [hu0, h0, Nat.zero_testBit]; rfl
  · rw [hv0, h0, Nat.zero_testBit]; cases (ofFin u t0.val).testBit α <;> rfl
  · rw [hw0, h0, Nat.zero_testBit]; cases (ofFin u t0.val).testBit α <;> cases (ofFin v t0.val).testBit β <;> rfl

/-! ## Bilinear algorithms -/

/-- A bilinear algorithm over F2 built on a 23-term decomposition `(u_t, v_t, w_t)`: an SLP over the 9 entries of `A`
whose values contain every `u_t` (the forms `u_t · a`), an SLP over the 9 entries of `B` containing every `v_t`, the
23 products `m_t`, and an SLP over the 23 products containing the 9 outputs `C_ik = ∑_t w_t[3k+i] m_t`
(the rows `rowD w γ`, `γ = 3k+i < 9`). -/
structure BilinAlg where
  u : Fin 23 → Nat
  v : Fin 23 → Nat
  w : Fin 23 → Nat
  decomp : IsDecomp u v w
  PA : SLP
  PB : SLP
  PC : SLP
  hA : Computes 9 PA (fun x => ∃ t, u t = x)
  hB : Computes 9 PB (fun x => ∃ t, v t = x)
  hC : Computes 23 PC (fun x => ∃ γ, γ < 9 ∧ rowD w γ = x)

/-- the number of additions: the gates of the three programs -/
def BilinAlg.additions (A : BilinAlg) : Nat := A.PA.length + A.PB.length + A.PC.length

end AddLB
