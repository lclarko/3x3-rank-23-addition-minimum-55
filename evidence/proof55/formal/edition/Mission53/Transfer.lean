module
public import Mission53.Split
public import Mission53.Partial
/-! Transferring a bound for active lists to an integer cost bound.
The last corollary takes a full rank hypothesis as an optional alternative. -/
@[expose] public section
namespace Mission53
open AddLB

def binary (u : Fin 23 → Nat → Int) : Leg := fun t => red 9 (u t)

theorem active_binary_cost (side : ActiveSideBound) (A : BilinAlg)
    (hl : ∀ t, Live A.u A.v A.w t) :
    13 ≤ A.PA.length ∧ 13 ≤ A.PB.length ∧ 27 ≤ A.PC.length := by
  have v := isDecomp_cyc A.decomp
  have w := isDecomp_cyc v
  have lv : ∀ t, Live A.v A.w A.u t := fun t => live_cycle.mp (hl t)
  have lw : ∀ t, Live A.w A.u A.v t := fun t => live_cycle.mp (lv t)
  exact ⟨pa_ge A (side _ _ _ A.decomp hl), pb_ge A (side _ _ _ v lv),
    pc_ge A (fun t => (hl t).2.2) (side _ _ _ w lw)⟩

theorem active_Z_cost (side : ActiveSideBound) (A : BilinAlgZ)
    (hl : ∀ t, Live (binary A.u) (binary A.v) (binary A.w) t) :
    53 ≤ A.additions := by
  obtain ⟨B,e,le⟩ := reduce_alg A (fun t => (hl t).1) (fun t => (hl t).2.1)
  have liveB : ∀ t, Live B.u B.v B.w t := by
    intro t
    unfold Live
    rw [(e t).1,(e t).2.1,(e t).2.2]
    exact hl t
  obtain ⟨ha,hb,hc⟩ := active_binary_cost side B liveB
  unfold BilinAlg.additions at le
  omega

theorem input_except (side : ActiveSideBound) (hq : PointRanks)
    (x : Fin 23 → Nat → Int) (P : ZSLP)
    (hp : ZComputes 9 P (fun z => ∃ s, x s = z))
    {v w : Leg} (hd : IsDecomp (binary x) v w) {t : Fin 23}
    (ht : ¬ Live (binary x) v w t) : 14 ≤ P.length := by
  obtain ⟨wf,_,hcount,_⟩ := zred_spec 9 P hp.1
  have h := lifted_side side hq hd ht _ wf (fun i hi =>
    zred_isVal hp.1 (hp.2 (x i) ⟨i,rfl⟩) (remaining_live hd hq ht i hi).1)
  exact Nat.le_trans h hcount

/-- The inactive reduction uses a different transpose charge. The extra cost
comes from three injective 22-label sides and their final-gate splits. -/
theorem inactive_Z_cost (side : ActiveSideBound) (hq : PointRanks)
    (A : BilinAlgZ) {t : Fin 23}
    (ht : ¬ Live (binary A.u) (binary A.v) (binary A.w) t) :
    14 ≤ A.PA.length ∧ 14 ≤ A.PB.length ∧ 27 ≤ A.PC.length := by
  have hd : IsDecomp (binary A.u) (binary A.v) (binary A.w) := isDecomp_red A.decomp
  have dv := isDecomp_cyc hd
  have dw := isDecomp_cyc dv
  have hn : ¬ Live (binary A.v) (binary A.w) (binary A.u) t := fun e => ht (live_cycle.mpr e)
  have hm : ¬ Live (binary A.w) (binary A.u) (binary A.v) t := fun e => hn (live_cycle.mpr e)
  have ha := input_except side hq A.u A.PA A.hA hd ht
  have hb := input_except side hq A.v A.PB A.hB dv hn
  obtain ⟨Q,wf,hc,hvals⟩ := ztranspose_except A t
    (fun j hj => (remaining_live hd hq ht j hj).2.2)
  have hw := lifted_side side hq dw hm Q wf hvals
  exact ⟨ha,hb,by omega⟩

theorem of_active_bound (side : ActiveSideBound) (hq : PointRanks) (A : BilinAlgZ) :
    53 ≤ A.additions := by
  by_cases active : ∀ t, Live (binary A.u) (binary A.v) (binary A.w) t
  · exact active_Z_cost side A active
  · obtain ⟨t,ht⟩ := Classical.not_forall.mp active
    obtain ⟨ha,hb,hc⟩ := inactive_Z_cost side hq A ht
    unfold BilinAlgZ.additions
    omega

/-- A separate optional corollary for readers using the full binary rank theorem. -/
theorem of_full_rank (side : ActiveSideBound)
    (h22 : ∀ u v w : Fin 22 → Nat, ¬ IsDecomp u v w) (A : BilinAlgZ) :
    53 ≤ A.additions :=
  active_Z_cost side A (allFactorsNonzero_of_noDecomp22 h22 _ _ _ (isDecomp_red A.decomp))

end Mission53
#print axioms Mission53.of_active_bound
#print axioms Mission53.of_full_rank
