module
public import Mission53.CoverTable
public import Mission53.QCaps
/-!
Use the local derivation at its own step of the induction on the old table.
This prevents any later numerical consequence of 321 from being assumed.
-/
@[expose] public section
namespace Mission53.RR.Q321
open Reduction

def sources : List Nat := cited.erase 321
def Used167 : Prop := Assumptions sources

theorem selection : sources.length = 167 ∧ 303 ∉ sources ∧ 321 ∉ sources ∧
    492 ∉ sources ∧ 495 ∉ sources := by decide +kernel

theorem step (local321 : Earlier → Claim 321) (h : Used167)
    (i : Nat) (hi : i < 495) : Claim i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases specific : i = 321
    · subst i
      exact local321 (fun j hj => ih j hj (by omega))
    · have ok := List.all_eq_true.mp accounted i (List.mem_range.mpr hi)
      rcases Bool.or_eq_true_iff.mp ok with source | proved
      · have here : i ∈ sources :=
          (List.mem_erase_of_ne specific).mpr (List.contains_iff_mem.mp source)
        exact restricted _ _ (h i here)
      · obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp proved
        have match_i := beq_iff_eq.mp eq
        subst i
        exact rule_step r (List.all_eq_true.mp row_checks r hr) hi
          (fun j hj => ih j hj (by omega))

set_option maxRecDepth 10000 in
theorem complete (local321 : Earlier → Claim 321) (h : Used167) : Inputs := by
  apply inputs_of_proper
  intro b hb hn
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem hb
  have eq : row i = b := by
    simp only [row,List.getD,List.getElem?_eq_getElem hi,Option.getD,e]
  have small : i < 495 := by
    rw [size] at hi
    by_cases last : i = 495
    · subst i
      rw [← eq] at hn
      exact False.elim (hn rfl)
    · omega
  rw [← eq]
  exact step local321 h i small

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.selection
#print axioms Mission53.RR.Q321.complete
