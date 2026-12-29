import Conjuncts
import Mission53.QTransfer
/- Bridge between the cited projected statements and the actual Lean
   premise. No assertion that a cited theorem was locally recompiled. -/
namespace Cited
open Mission53.RR
open Mission53.RR.Reduction (row)
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 1024

theorem identities : selected = Q321.sources.map (fun i => (i,(row i).lower)) := by
  decide +kernel

theorem range_all : wang_table.length = 496 ∧
    (List.range 496).all (fun i => wang_table[i]! == (row i).basis) = true := by
  decide +kernel

theorem addresses : selected.length = 167 ∧ (selected.map Prod.fst).Nodup ∧
    Q321.sources.all (fun i => decide (i<495 ∧ i≠303 ∧ i≠321 ∧ i≠492)) = true := by
  decide +kernel

theorem conditions (i : Nat) (hi : i ∈ Q321.sources) :
    conditions_of_element i = (row i).basis.map mask_matrix := by
  have n := (of_decide_eq_true (List.all_eq_true.mp addresses.2.2 i hi)).1
  have eq := beq_iff_eq.mp (List.all_eq_true.mp range_all.2 i (List.mem_range.mpr (by omega)))
  unfold conditions_of_element
  rw [eq]

theorem source_iff : Projected ↔ Q321.Used167 := by
  constructor
  · intro h i member
    apply (equivalent _ _).mp
    rw [← conditions i member]
    exact h (i,(row i).lower) (by rw [identities]; exact List.mem_map.mpr ⟨i,member,rfl⟩)
  · intro h t seen
    rw [identities] at seen
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp seen
    dsimp only
    rw [conditions i member]
    exact (equivalent _ _).mpr (h i member)

theorem from_twelve (published : Twelve) : Q321.Used167 :=
  source_iff.mp (take_bounds published)
end Cited
#check Cited.source_iff
#check Cited.from_twelve
#print axioms Cited.source_iff
#print axioms Cited.from_twelve
