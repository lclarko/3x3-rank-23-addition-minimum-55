/- Adapted for this paper from T. S. Tomar, additions_lean, v1.0 (Apache-2.0).
   Changes include partial transposition and integer transfer from Transpose and Zred.
   See proof/AddLB/LICENSE and RIGHTS.md. -/
module
public import Mission53.Model

/-!
Partial transposition, adapted from `AddLB.Transpose.transpose_core` and
`AddLB.Transpose.transpose`. The construction and pairing invariants are
unchanged; the final filled-register estimate permits one exceptional column.
The integer-facing consequence adapts only the output-program reduction from
`AddLB.Zred.reduce_alg`; it does not assume nonzero reduced input factors or an
external rank theorem.
-/
@[expose] public section
namespace Mission53
open AddLB

/-- All but possibly register t are filled, so at most one count is missing. -/
theorem cnt_except (reg : Nat → Option Nat) (q t : Nat)
    (hfill : ∀ j, j < q → j ≠ t → reg j ≠ none) : q ≤ cnt reg q + 1 := by
  by_cases ht : t < q
  · have hall : ∀ j, j < q → upd reg t (some 0) j ≠ none := by
      intro j hj
      by_cases he : j = t
      · subst j; simp [upd_same]
      · rw [upd_ne reg (some 0) he]
        exact hfill j hj he
    have hc := cnt_upd reg t (some 0) q ht
    rw [cnt_full _ q hall] at hc
    simp only [ind] at hc
    omega
  · have hall : ∀ j, j < q → reg j ≠ none := by
      intro j hj
      apply hfill j hj
      omega
    rw [cnt_full reg q hall]
    omega

/-- Core partial-transposition bound with selected original output nodes.
    At most one original input column may vanish or be left unrequested. -/
theorem transpose_core_except (p q : Nat) (P : SLP) (hP : WF q P)
    (sel r : Nat → Nat)
    (hsel : ∀ i, i < p → sel i < q + P.length ∧ val q P (sel i) = r i)
    (t : Nat) (hcol : ∀ j, j < q → j ≠ t → colOf p r j ≠ 0) :
    ∃ Q : SLP, WF p Q ∧ Q.length + q ≤ P.length + p + 1 ∧
      ∀ j, j < q → j ≠ t → IsVal p Q (colOf p r j) := by
  obtain ⟨hok1, hphi1, hcnt1⟩ :=
    inject_spec p q P sel r (q + P.length) hsel p (Nat.le_refl p)
  obtain ⟨hok2, hphi2, hcnt2⟩ :=
    gatePhase_spec p q (colOf p r) P (inject p sel p TState.init) hP hok1 hphi1
  have hS : ∀ j, j < q →
      (gatePhase p q P (inject p sel p TState.init)).S p j = colOf p r j := by
    intro j hj
    have h := hphi2 j
    have hu := phiG_units q
      ((gatePhase p q P (inject p sel p TState.init)).S p) j q (Nat.le_refl q)
    have hv : val q [] = fun c => if c < q then 2 ^ c else 0 := rfl
    rw [hv, hu] at h
    simpa [hj] using h
  have hfill : ∀ j, j < q → j ≠ t →
      (gatePhase p q P (inject p sel p TState.init)).reg j ≠ none := by
    intro j hj hjt hnone
    apply hcol j hj hjt
    rw [← hS j hj]
    show ov p _ ((gatePhase p q P (inject p sel p TState.init)).reg j) = 0
    rw [hnone]
    rfl
  refine ⟨(gatePhase p q P (inject p sel p TState.init)).Q, hok2.1, ?_,
    fun j hj hjt => ?_⟩
  · have hc := cnt_except _ q t hfill
    omega
  · have hne : (gatePhase p q P (inject p sel p TState.init)).S p j ≠ 0 := by
      rw [hS j hj]
      exact hcol j hj hjt
    obtain ⟨v, hv⟩ := ov_ne_zero hne
    have hvalid := hok2.2 j
    rw [hv] at hvalid
    refine ⟨v, hvalid, ?_⟩
    have h := hS j hj
    simp only [TState.S, hv] at h
    exact h

/-- Transposition with at most one exceptional column; the exceptional index may
    also lie beyond q. The cost estimate conservatively allows one missing tap. -/
theorem transpose_except (p q : Nat) (r : Nat → Nat) (P : SLP)
    (hP : Computes q P (fun x => ∃ i, i < p ∧ r i = x))
    (t : Nat) (hcol : ∀ j, j < q → j ≠ t → colOf p r j ≠ 0) :
    ∃ Q : SLP, WF p Q ∧ Q.length + q ≤ P.length + p + 1 ∧
      ∀ j, j < q → j ≠ t → IsVal p Q (colOf p r j) := by
  have hex : ∀ i, i < p → ∃ v, v < q + P.length ∧ val q P v = r i :=
    fun i hi => hP.2 (r i) ⟨i, hi, rfl⟩
  let sel : Nat → Nat := fun i => if h : i < p then Classical.choose (hex i h) else 0
  have hsel : ∀ i, i < p → sel i < q + P.length ∧ val q P (sel i) = r i := by
    intro i hi
    have hs : sel i = Classical.choose (hex i hi) := by simp [sel, hi]
    rw [hs]
    exact Classical.choose_spec (hex i hi)
  exact transpose_core_except p q P hP.1 sel r hsel t hcol

/-- Partial output transposition after reduction modulo two. No assumption on
    reduced U or V factors is used; all reduced W factors except t are nonzero. -/
theorem ztranspose_except (A : BilinAlgZ) (t : Fin 23)
    (hcol : ∀ j, j ≠ t → red 9 (A.w j) ≠ 0) :
    ∃ Q : SLP, WF 9 Q ∧ Q.length + 13 ≤ A.PC.length ∧
      ∀ j, j ≠ t → IsVal 9 Q (red 9 (A.w j)) := by
  have hd := isDecomp_red A.decomp
  obtain ⟨wfC, _, lenC, _⟩ := zred_spec 23 A.PC A.hC.1
  have hrows : Computes 23 (zred 23 A.PC).1
      (fun x => ∃ i, i < 9 ∧ rowD (fun j => red 9 (A.w j)) i = x) := by
    refine ⟨wfC, ?_⟩
    rintro x ⟨i, hi, rfl⟩
    have hne : red 23 (rowDZ A.w i) ≠ 0 := by
      rw [red_rowDZ A.w hi]
      exact rowD_ne_zero hd hi
    have hv := zred_isVal A.hC.1
      (A.hC.2 (rowDZ A.w i) ⟨i, hi, rfl⟩) hne
    rwa [red_rowDZ A.w hi] at hv
  have hcolumns : ∀ j, j < 23 → j ≠ t.val →
      colOf 9 (rowD (fun j => red 9 (A.w j))) j ≠ 0 := by
    intro j hj hjt
    rw [colOf_rowD (fun j => red 9 (A.w j)) (fun _ => red_lt_512 _) ⟨j, hj⟩]
    apply hcol ⟨j, hj⟩
    intro he
    exact hjt (congrArg Fin.val he)
  obtain ⟨Q, hQ, hlen, hvals⟩ := transpose_except 9 23
    (rowD (fun j => red 9 (A.w j))) (zred 23 A.PC).1 hrows t.val hcolumns
  refine ⟨Q, hQ, by omega, ?_⟩
  intro j hjt
  have hjval : j.val ≠ t.val := by
    intro he
    exact hjt (Fin.ext he)
  have hv := hvals j.val j.isLt hjval
  rwa [colOf_rowD (fun j => red 9 (A.w j)) (fun _ => red_lt_512 _) j] at hv

end Mission53

#print axioms Mission53.cnt_except
#print axioms Mission53.transpose_core_except
#print axioms Mission53.transpose_except
#print axioms Mission53.ztranspose_except
