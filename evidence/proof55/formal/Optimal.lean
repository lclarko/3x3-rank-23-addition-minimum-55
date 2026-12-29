import Roster
import Mission53.QResult
import ProgramProof.Selectors
/-!
Conditional optimum. The single-leg and matching inclusions are external,
as are the restricted inequalities in Used167. The four older list inclusions
are not parameters. The operational model and upper witness are from v1.
-/
namespace Price55
open AddLB Mission53 Mission53.RR
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def Short (u : Leg) : Prop := ∃ r ∈ shortRows, Presents u r.words
def Long (u : Leg) : Prop := ∃ r ∈ longRows, Presents u r.words

/-- Exhaustion of a single side in its original frame, with unpriced companions. -/
def SingleCoverage : Prop := ∀ (u : Leg), ActiveLeg u → ∀ (P : SLP),
  Computes 9 P (fun x => ∃ i, u i = x) → P.length ≤ 13 → Short u

/-- Exhaustion of matchings in one compatible frame. No cost bound on w. -/
def MatchingCoverage : Prop := ∀ (u v w : Leg), IsDecomp u v w →
  (∀ i, Live u v w i) → Short u → Short v → Long w

theorem floor23 (c : SingleCoverage) : ActiveSideBound := by
  intro u v w hd live P hp
  by_cases high : 13 ≤ P.length
  · exact high
  obtain ⟨r,h,act⟩ := c u ⟨v,w,hd,live⟩ P hp (by omega)
  have good := List.all_eq_true.mp short_ok _ h
  simp only [audited,Bool.and_eq_true] at good
  exact price good.1.1.1.1 good.1.1.1.2 act P hp

theorem long_price {u : Leg} (l : Long u) : LGe 9 (fun x => ∃ i, u i = x) 16 := by
  obtain ⟨r,h,a,p⟩ := l
  have good := List.all_eq_true.mp long_ok _ h
  simp only [raw,Bool.and_eq_true,decide_eq_true_eq] at good
  intro P hp
  obtain ⟨nd,sub,_⟩ := bound_demand good.1 a u p P hp
  rw [← ngates a P]
  exact Nat.le_trans good.2 (nd.length_le_of_subset sub)

theorem map_distinct (a : Frame) (xs : List Nat) (h : xs.Nodup) :
    (xs.map a.f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro e
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp e
    exact hx ((a.inj eq) ▸ hz)

theorem map_repeat (a : Frame) (xs : List Nat) (x : Nat) :
    (xs.map a.f).count (a.f x) = xs.count x := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    by_cases e : y = x
    · subst y
      simp [ih]
    · have ne : a.f y ≠ a.f x := fun q => e (a.inj q)
      simp [ih,e,ne]

theorem duplicated {u : ShortLeg} (p : Fin 22) :
    List.ofFn (duplicate u p) = List.ofFn u ++ [u p] := by
  rw [List.ofFn_succ_last]
  have h : (fun i : Fin 22 => duplicate u p i.castSucc) = u := by
    funext i
    simp [duplicate,grow,i.isLt]
  rw [h]
  rfl

theorem floor22 (c : SingleCoverage) (u : ShortLeg) (a : ActiveLeg u) :
    LGe 9 (fun x => ∃ i, u i = x) 14 := by
  intro P hp
  by_cases hi : 14 ≤ P.length
  · exact hi
  have dup (p : Fin 22) : Short (duplicate u p) := by
    apply c _ (duplicate_active a p) P _ (by omega)
    refine ⟨hp.1,?_⟩
    intro x hx
    have val := List.mem_ofFn.mpr hx
    rw [duplicated,List.mem_append,List.mem_singleton] at val
    exact hp.2 _ (val.elim List.mem_ofFn.mp (fun e => ⟨p,e.symm⟩))
  by_cases nd : (List.ofFn u).Nodup
  · obtain ⟨r,h,b,p⟩ := dup 0
    have good := List.all_eq_true.mp short_ok _ h
    simp only [audited,Bool.and_eq_true,decide_eq_true_eq] at good
    rw [duplicated,List.map_append] at p
    have sub : (List.ofFn u).map b.f ⊆ r.words.eraseDups := by
      intro x hx
      exact List.mem_eraseDups.mpr (p.mem_iff.mp (List.mem_append_left _ hx))
    have bound := (map_distinct b _ nd).length_le_of_subset sub
    simp only [List.length_map,List.length_ofFn] at bound
    have small := good.1.2
    omega
  · rw [List.nodup_iff_count] at nd
    obtain ⟨x,hx⟩ := Classical.not_forall.mp nd
    obtain ⟨i,hi'⟩ := List.mem_ofFn.mp (List.count_pos_iff.mp
      (show 0 < (List.ofFn u).count x by omega))
    obtain ⟨r,h,b,p⟩ := dup i
    have good := List.all_eq_true.mp short_ok _ h
    simp only [audited,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    rw [duplicated,hi',List.map_append,List.map_singleton] at p
    have bound := good.2 (b.f x) (p.mem_iff.mp (by simp))
    rw [← p.count_eq,List.count_append,map_repeat] at bound
    rw [show [b.f x].count (b.f x) = 1 by simp] at bound
    omega

theorem pair_lower (c : SingleCoverage) (d : MatchingCoverage) {u v w : Leg}
    (hd : IsDecomp u v w) (live : ∀ i, Live u v w i) {P Q R : SLP}
    (hp : Computes 9 P (fun x => ∃ i, u i = x))
    (hq : Computes 9 Q (fun x => ∃ i, v i = x))
    (hr : Computes 9 R (fun x => ∃ i, w i = x))
    (x : P.length ≤ 13) (y : Q.length ≤ 13) : 16 ≤ R.length := by
  have active : ActiveLeg u := ⟨v,w,hd,live⟩
  have active' : ActiveLeg v := ⟨w,u,isDecomp_cyc hd,fun i => live_cycle.mp (live i)⟩
  exact long_price (d u v w hd live (c u active P hp x) (c v active' Q hq y)) R hr

theorem sum_lower (c : SingleCoverage) (d : MatchingCoverage) (a : BilinAlg)
    (live : ∀ i, Live a.u a.v a.w i) : 55 ≤ a.additions := by
  obtain ⟨Q,hq,len⟩ := pc_transpose a (fun i => (live i).2.2)
  have v : ∀ i, Live a.v a.w a.u i := fun i => live_cycle.mp (live i)
  have w : ∀ i, Live a.w a.u a.v i := fun i => live_cycle.mp (v i)
  have d1 := a.decomp
  have d2 := isDecomp_cyc d1
  have d3 := isDecomp_cyc d2
  have u13 := floor23 c _ _ _ d1 live _ a.hA
  have v13 := floor23 c _ _ _ d2 v _ a.hB
  have w13 := floor23 c _ _ _ d3 w _ hq
  have uv := pair_lower c d d1 live a.hA a.hB hq
  have vw := pair_lower c d d2 v a.hB hq a.hA
  have wu := pair_lower c d d3 w hq a.hA a.hB
  unfold BilinAlg.additions
  omega

theorem integer_lower (num : Q321.Used167) (c : SingleCoverage) (d : MatchingCoverage)
    (a : BilinAlgZ) : 55 ≤ a.additions := by
  by_cases live : ∀ i, Live (binary a.u) (binary a.v) (binary a.w) i
  · obtain ⟨b,e,len⟩ := reduce_alg a (fun t => (live t).1) (fun t => (live t).2.1)
    refine Nat.le_trans (sum_lower c d b ?_) len
    intro t
    unfold Live
    rw [(e t).1,(e t).2.1,(e t).2.2]
    exact live t
  · obtain ⟨i,dead⟩ := Classical.not_forall.mp live
    exact inactive_ge55 (Q321.input167 num) (floor23 c)
      (fun u h _ => floor22 c u h) a dead

/-- Arbitrary integer multipliers are allowed on the lower-bound side. -/
theorem operational (num : Q321.Used167) (c : SingleCoverage) (d : MatchingCoverage)
    (s : Run.Program) (legal : Run.Legal s) (ok : Run.Works s) : 55 ≤ s.cost :=
  integer_lower num c d (Run.compile s legal ok)

/-- The upper endpoint uses the explicit ordinary signed circuit of v1. -/
theorem optimal (num : Q321.Used167) (c : SingleCoverage) (d : MatchingCoverage) :
    Run.Minimum 55 := by
  refine ⟨Run.upper55,?_⟩
  rintro _ ⟨s,ordinary,ok,rfl⟩
  exact operational num c d s ordinary.toLegal ok

end Price55
#check Price55.optimal
#print Price55.SingleCoverage
#print Price55.MatchingCoverage
#print axioms Price55.floor22
#print axioms Price55.floor23
#print axioms Price55.pair_lower
#print axioms Price55.sum_lower
#print axioms Price55.operational
#print axioms Price55.optimal
