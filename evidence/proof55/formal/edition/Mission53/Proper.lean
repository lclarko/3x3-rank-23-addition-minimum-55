module
public import Mission53.Original
/-!
No numerical premise at the zero subspace is needed. Two rank-21 point
inequalities and the transpose block operator imply length at least 22.
This applies to all binary identities, including padded ones.
-/
@[expose] public section
namespace Mission53.RR
open AddLB

/-- The original rows except the one on the full matrix product. -/
def ProperInputs : Prop :=
  ∀ b ∈ rows, b.basis ≠ [] → Fact (spanWords b.basis) b.lower

namespace Proper

theorem remove_point {n : Nat} (u : Fin n → Nat) (i : Fin n) (nz : u i ≠ 0) :
    outsideCount [0,u i] u + 1 ≤ outsideCount [0] u := by
  let L := (List.finRange n).filter (fun j => decide (u j ∉ [0,u i]))
  have miss : i ∉ L := by simp [L]
  have nod : (i::L).Nodup := List.nodup_cons.mpr
    ⟨miss,List.Pairwise.filter _ (List.nodup_finRange n)⟩
  have sub : i::L ⊆ (List.finRange n).filter (fun j => decide (u j ∉ [0])) := by
    intro j he
    refine List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩
    rcases List.mem_cons.mp he with h|h
    · subst j;simp [nz]
    · have z : u j ∉ [0,u i] := of_decide_eq_true (List.mem_filter.mp h).2
      simp_all
  exact nod.length_le_of_subset sub

theorem point_image (r2 : Fact [0,10] 21) (r3 : Fact [0,84] 21)
    {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (few : outsideCount [0] u ≤ 21) (i : Fin n) (nz : u i ≠ 0) :
    PointProof.representative (u i) = 1 := by
  have pos := Nat.pos_of_ne_zero nz
  have small := (hd.1 i).1
  have which := (PointProof.entry_good _ pos small).2.2.1
  obtain ⟨v',w',hd'⟩ := (PointProof.action_frame _ pos small u).realizable ⟨v,w,hd⟩
  by_cases pure : PointProof.representative (u i) = 1
  · exact pure
  have bound : Fact [0,PointProof.representative (u i)] 21 := by
    rcases which.resolve_left pure with e|e
    · rw [e];exact r2
    · rw [e];exact r3
  have out := Nat.le_trans (bound _ _ _ _ hd') (PointProof.outside_transport _ pos small u)
  have cut := remove_point u i nz
  omega

def swapBlock (j : Nat) := 2^(3*(j%3)+j/3)

theorem swap_full : Full swapBlock := by
  apply inv_full (G:=swapBlock)
  decide +kernel

def nonzero (x : Nat) := decide (x ∉ [0])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem swap_cost : ∀ x, x < 512 → (x ≠ 0 → PointProof.representative x = 1) →
    (smallImages (combine swapBlock x 9)).length ≤ 2^(nonzero x).toNat := by
  decide +kernel

theorem length_bound (L : List Nat) (ok : ∀ x ∈ L, x < 512 ∧ (x ≠ 0 → PointProof.representative x = 1)) :
    (L.map (fun a => (smallImages (combine swapBlock a 9)).length)).prod ≤
      2^(L.countP nonzero) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have nx := ok x List.mem_cons_self
    have a := swap_cost x nx.1 nx.2
    have b := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have le := Nat.mul_le_mul a b
    rw [← Nat.pow_add] at le
    simp only [List.map_cons,List.prod_cons,List.countP_cons]
    cases h : nonzero x <;> simp [h, Nat.add_comm] at le ⊢ <;> exact le

theorem ordered {n : Nat} (u : Fin n → Nat) :
    words u = (List.finRange n).map u := by
  apply List.ext_getElem
  · simp [words]
  · intro i h _
    have hi : i < n := by simpa [words] using h
    simp [words,ofFin,hi]

end Proper

/-- The rank-two and rank-three point lower bounds alone force at least
twenty-two nonzero first factors. A first factor can occur without activity. -/
theorem zero_from_points (r2 : Fact [0,10] 21) (r3 : Fact [0,84] 21) : Fact [0] 22 := by
  intro n u v w hd
  by_cases high : 22 ≤ outsideCount [0] u
  · exact high
  have few : outsideCount [0] u ≤ 21 := by omega
  have ok : ∀ x ∈ words u, x < 512 ∧ (x ≠ 0 → PointProof.representative x = 1) := by
    rw [Proper.ordered]
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨(hd.1 i).1,Proper.point_image r2 r3 hd few i⟩
  have lo := block_bound hd Proper.swap_full
  rw [load_prod] at lo
  have le := Nat.le_trans lo (Proper.length_bound _ ok)
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  change 27 ≤ (words u).countP Proper.nonzero at h
  rw [Proper.ordered,List.countP_map,List.countP_eq_length_filter] at h
  change 27 ≤ outsideCount [0] u at h
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem inputs_of_proper (h : ProperInputs) : Inputs := by
  have r2 : Fact [0,10] 21 :=
    h ⟨493,[10],21,2⟩ (List.mem_of_getElem? (i:=493) rfl) (by decide)
  have r3 : Fact [0,84] 21 :=
    h ⟨494,[84],21,2⟩ (List.mem_of_getElem? (i:=494) rfl) (by decide)
  intro b hb
  by_cases hz : b.basis = []
  · have check : rows.all (fun a => !a.basis.isEmpty || a.lower == 22) = true := by
      set_option maxRecDepth 10000 in decide +kernel
    have k := List.all_eq_true.mp check b hb
    have val : b.lower = 22 := by simpa [hz] using k
    rw [val,hz]
    exact zero_from_points r2 r3
  · exact h b hb hz

end Mission53.RR
#print axioms Mission53.RR.zero_from_points
#print axioms Mission53.RR.inputs_of_proper
