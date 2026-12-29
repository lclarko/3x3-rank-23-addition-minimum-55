module
public import Mission53.QProofFast
/-!
The 16 actual cases. Every zero-tagged entry is checked, using a proof
of equality to the elementary bit-matrix product.
-/
@[expose] public section
namespace Mission53.RR.Q321.Quick
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

theorem good0 : case0.good = true := by
  rw [← accurate]
  decide +kernel

theorem good1 : case1.good = true := by
  rw [← accurate]
  decide +kernel

theorem good2 : case2.good = true := by
  rw [← accurate]
  decide +kernel

theorem good3 : case3.good = true := by
  rw [← accurate]
  decide +kernel

theorem good4 : case4.good = true := by
  rw [← accurate]
  decide +kernel

theorem good5 : case5.good = true := by
  rw [← accurate]
  decide +kernel

theorem good6 : case6.good = true := by
  rw [← accurate]
  decide +kernel

theorem good7 : case7.good = true := by
  rw [← accurate]
  decide +kernel

theorem good8 : case8.good = true := by
  rw [← accurate]
  decide +kernel

theorem good9 : case9.good = true := by
  rw [← accurate]
  decide +kernel

theorem good10 : case10.good = true := by
  rw [← accurate]
  decide +kernel

theorem good11 : case11.good = true := by
  rw [← accurate]
  decide +kernel

theorem good12 : case12.good = true := by
  rw [← accurate]
  decide +kernel

theorem good13 : case13.good = true := by
  rw [← accurate]
  decide +kernel

theorem good14 : case14.good = true := by
  rw [← accurate]
  decide +kernel

theorem good15 : case15.good = true := by
  rw [← accurate]
  decide +kernel

theorem checked : scalarCases.all (fun c => c.good) = true := by
  simp only [scalarCases,List.all_cons,List.all_nil,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11,good12,good13,good14,good15]
  rfl

theorem reject_all (L : List Nat) (h : L ∈ residual) : ¬ ScalarOK L := by
  have hm : L ∈ scalarCases.map ScalarCase.words := cases_words.symm ▸ h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  exact he ▸ ScalarCase.reject c (List.all_eq_true.mp checked c hc)

end Mission53.RR.Q321.Quick
#print axioms Mission53.RR.Q321.Quick.reject_all
