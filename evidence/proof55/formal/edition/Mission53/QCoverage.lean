module
public import Mission53.QCoverageData
@[expose] public section
namespace Mission53.RR.Q321

theorem singleton_bound {L : List Nat} (h : Meets L) {x a : Nat}
    (hz : ([x],a) ∈ cuts) : L.count x ≤ a := by
  have hb := h.2.2 ([x],a) hz
  change (L.filter (fun b => decide (b ∈ [x]))).length ≤ a at hb
  simp only [List.mem_singleton] at hb
  rw [List.filter_eq x, List.length_replicate] at hb
  exact hb

theorem coverageSlots_cuts : ∀ z ∈ coverageSlots, ([z.1],z.2) ∈ cuts := by
  decide +kernel

theorem coverageSlots_domain : ∀ x ∈ choices,
    x ∈ coverageSlots.map Prod.fst ∨ ([x],0) ∈ cuts := by
  decide +kernel

/-- Exact coverage of the literal 17-element cut system in QData. -/
theorem cover {L : List Nat} (h : Meets L) : ∃ M ∈ survivors, L.Perm M := by
  have hd : L ⊆ coverageSlots.map Prod.fst := by
    intro x hx
    rcases coverageSlots_domain x (h.2.1 hx) with hm | hz
    · exact hm
    · have hc := singleton_bound h hz
      have hp := List.count_pos_iff.mpr hx
      omega
  have hc : Caps coverageSlots L := by
    intro z hz
    exact singleton_bound h (coverageSlots_cuts z hz)
  simpa using checkCover_sound coverageChecked hd hc (show Meets ([]++L) from h)

end Mission53.RR.Q321
