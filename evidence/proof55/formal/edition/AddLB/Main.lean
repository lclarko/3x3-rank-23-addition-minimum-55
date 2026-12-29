module
public import AddLB.Bilinear
/-! # AddLB.Main: the reduction theorem over F2

`additions = gates(P_A) + gates(P_B) + gates(P_C)`, and

* (c) `gates(P_A) ≥ l(U)`, `gates(P_B) ≥ l(V)`: the programs compute `U` and `V` (`pa_ge`, `pb_ge`);
* (b) `gates(P_C) ≥ l(W) + 14`: transposition turns `P_C` (rows of the 9 × 23 decoding matrix `D`, no zero column)
  into a program for the columns `w_t` with `|P_C| + 9 - 23` gates (`pc_transpose`, `pc_ge`);
* (d) a bound for the first side of every decomposition holds for the other two sides (`sideBound_v`, `sideBound_w`).

Hence `additions ≥ 3k + 14` when `l(U) ≥ k` for every rank-23 decomposition (`additions_ge`), and `≥ 50` at `k = 12`
(`additions_ge_50`). The two hypotheses are `AllFactorsNonzero` (from the rank-23 release; `additions_ge_50_of_rank`
takes the rank statement "no 22-term decomposition" instead) and `SideBound k`. -/
@[expose] public section

namespace AddLB

/-- **The per-side bound at level `k`**: in every 23-term decomposition over F2, every SLP over the 9 entries of `A`
computing all the `u_t` has at least `k` gates (`l(U) ≥ k`). -/
def SideBound (k : Nat) : Prop :=
  ∀ u v w : Fin 23 → Nat, IsDecomp u v w → LGe 9 (fun x => ∃ t, u t = x) k

/-- (d) the bound transfers to the second side -/
theorem sideBound_v {k : Nat} (hS : SideBound k) {u v w : Fin 23 → Nat} (hd : IsDecomp u v w) :
    LGe 9 (fun x => ∃ t, v t = x) k :=
  hS v w u (isDecomp_cyc hd)

/-- (d) the bound transfers to the third side -/
theorem sideBound_w {k : Nat} (hS : SideBound k) {u v w : Fin 23 → Nat} (hd : IsDecomp u v w) :
    LGe 9 (fun x => ∃ t, w t = x) k :=
  hS w u v (isDecomp_cyc (isDecomp_cyc hd))

/-- (c) `gates(P_A) ≥ l(U)` -/
theorem pa_ge (A : BilinAlg) {k : Nat} (h : LGe 9 (fun x => ∃ t, A.u t = x) k) : k ≤ A.PA.length :=
  h A.PA A.hA

/-- (c) `gates(P_B) ≥ l(V)` -/
theorem pb_ge (A : BilinAlg) {k : Nat} (h : LGe 9 (fun x => ∃ t, A.v t = x) k) : k ≤ A.PB.length :=
  h A.PB A.hB

/-- (b) transposition of the decoding program: if every `w_t` is nonzero, there is an SLP over 9 inputs computing all
the `w_t` with at most `gates(P_C) - 14` gates -/
theorem pc_transpose (A : BilinAlg) (hw : ∀ t, A.w t ≠ 0) :
    ∃ Q : SLP, Computes 9 Q (fun x => ∃ t, A.w t = x) ∧ Q.length + 14 ≤ A.PC.length := by
  have hcol : ∀ j, j < 23 → colOf 9 (rowD A.w) j ≠ 0 := fun j hj => colOf_rowD_ne_zero A.decomp hw hj
  obtain ⟨Q, hQ, hlen⟩ := transpose 9 23 (rowD A.w) A.PC A.hC hcol
  refine ⟨Q, ⟨hQ.1, ?_⟩, by omega⟩
  rintro x ⟨t, rfl⟩
  have := hQ.2 (colOf 9 (rowD A.w) t.val) ⟨t.val, t.isLt, rfl⟩
  rwa [colOf_rowD A.w (fun t => (A.decomp.1 t).2.2) t] at this

/-- (b) `gates(P_C) ≥ l(W) + 14` -/
theorem pc_ge (A : BilinAlg) (hw : ∀ t, A.w t ≠ 0) {k : Nat} (h : LGe 9 (fun x => ∃ t, A.w t = x) k) :
    k + 14 ≤ A.PC.length := by
  obtain ⟨Q, hQ, hlen⟩ := pc_transpose A hw
  have := h Q hQ
  omega

/-- **Main theorem, general level**: if `l(U) ≥ k` for every rank-23 decomposition over F2, every bilinear algorithm
over F2 built on a rank-23 decomposition uses at least `3k + 14` additions. -/
theorem additions_ge (k : Nat) (hRank : AllFactorsNonzero) (hSide : SideBound k) (A : BilinAlg) :
    3 * k + 14 ≤ A.additions := by
  have hA := pa_ge A (hSide A.u A.v A.w A.decomp)
  have hB := pb_ge A (sideBound_v hSide A.decomp)
  have hC := pc_ge A (fun t => (hRank A.u A.v A.w A.decomp t).2.2) (sideBound_w hSide A.decomp)
  unfold BilinAlg.additions
  omega

/-- **Main theorem**: if `l(U) ≥ 12` for every rank-23 decomposition over F2, every bilinear algorithm over F2 built on
a rank-23 decomposition uses at least 50 additions. -/
theorem additions_ge_50 (hRank : AllFactorsNonzero) (hSide : SideBound 12) (A : BilinAlg) : 50 ≤ A.additions :=
  additions_ge 12 hRank hSide A

/-- the main theorem with the rank hypothesis stated as "no 22-term decomposition of `<3,3,3>` over F2" -/
theorem additions_ge_of_rank (k : Nat) (h22 : ∀ u v w : Fin 22 → Nat, ¬ IsDecomp u v w) (hSide : SideBound k)
    (A : BilinAlg) : 3 * k + 14 ≤ A.additions :=
  additions_ge k (allFactorsNonzero_of_noDecomp22 h22) hSide A

theorem additions_ge_50_of_rank (h22 : ∀ u v w : Fin 22 → Nat, ¬ IsDecomp u v w) (hSide : SideBound 12)
    (A : BilinAlg) : 50 ≤ A.additions :=
  additions_ge_of_rank 12 h22 hSide A

end AddLB
