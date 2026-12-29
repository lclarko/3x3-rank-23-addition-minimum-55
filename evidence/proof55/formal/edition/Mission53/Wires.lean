module
public import Mission53.Model
public import Mission53.Count

@[expose] public section
namespace Mission53
open AddLB

/-- The requested values with duplicate occurrences removed. -/
def distinct {n : Nat} (u : Fin n → Nat) : List Nat := (List.ofFn u).eraseDups

/-- Ordinary coordinate input among the nine free XOR-program inputs. -/
def Coordinate (w : Nat) : Bool := (List.range 9).any (fun j => w == 2^j)

/-- Number of distinct requested values that are free coordinate inputs. -/
def taps {n : Nat} (u : Fin n → Nat) : Nat := ((distinct u).filter Coordinate).length

/-- Excess occurrences, including every occurrence beyond the first. -/
def repeats {n : Nat} (u : Fin n → Nat) : Nat := n - (distinct u).length

private theorem eraseDups_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups, List.mem_filter]
    · exact eraseDups_nodup (xs.filter (fun b => !b == a))
termination_by xs.length
decreasing_by
  have hf := List.length_filter_le (fun b => !b == a) xs
  simp only [List.length_cons]
  omega

private theorem distinct_nodup {n : Nat} (u : Fin n → Nat) : (distinct u).Nodup :=
  eraseDups_nodup (List.ofFn u)

private theorem mem_distinct {n : Nat} {u : Fin n → Nat} {w : Nat} :
    w ∈ distinct u ↔ ∃ t, u t = w := by
  simp only [distinct, List.mem_eraseDups, List.mem_ofFn]

private theorem distinct_length_le {n : Nat} (u : Fin n → Nat) :
    (distinct u).length ≤ n := by
  have hs : distinct u ⊆ List.ofFn u := by
    intro w hw
    exact List.mem_eraseDups.mp hw
  simpa only [List.length_ofFn] using (distinct_nodup u).length_le_of_subset hs

private theorem coordinate_iff {w : Nat} :
    Coordinate w = true ↔ ∃ j, j < 9 ∧ w = 2^j := by
  simp [Coordinate]

private theorem filter_partition_length (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun w => !(p w))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Distinct requests that are not free inputs each require a program gate. -/
theorem noncoordinate_demand {n : Nat} {u : Fin n → Nat} {P : SLP}
    (h : Computes 9 P (fun x => ∃ t, u t = x)) :
    ((distinct u).filter (fun w => !(Coordinate w))).length ≤ P.length := by
  let gates := (List.range P.length).map (fun j => val 9 P (9+j))
  have hs : (distinct u).filter (fun w => !(Coordinate w)) ⊆ gates := by
    intro w hw
    obtain ⟨hwu, hwn⟩ := List.mem_filter.mp hw
    obtain ⟨v, hv, he⟩ := h.2 w (mem_distinct.mp hwu)
    have h9 : 9 ≤ v := by
      by_cases hv9 : v < 9
      · have hwc : Coordinate w = true :=
          coordinate_iff.mpr ⟨v, hv9, he.symm.trans (val_input 9 P hv9)⟩
        simp [hwc] at hwn
      · omega
    apply List.mem_map.mpr
    refine ⟨v-9, List.mem_range.mpr (by omega), ?_⟩
    have heq : 9 + (v-9) = v := by omega
    simpa only [heq] using he
  have hn : ((distinct u).filter (fun w => !(Coordinate w))).Nodup :=
    List.Pairwise.filter _ (distinct_nodup u)
  simpa only [gates, List.length_map, List.length_range] using hn.length_le_of_subset hs

/-- Demand is the sum of excess occurrences, distinct free inputs, and paid gates. -/
theorem cost_wire {n : Nat} {u : Fin n → Nat} {P : SLP}
    (h : Computes 9 P (fun x => ∃ t, u t = x)) :
    n ≤ repeats u + taps u + P.length := by
  have hn := distinct_length_le u
  have hg := noncoordinate_demand h
  have hp := filter_partition_length (distinct u) Coordinate
  unfold repeats taps
  omega

/-- There are only nine possible distinct ordinary-coordinate taps. -/
theorem taps_upper {n : Nat} (u : Fin n → Nat) : taps u ≤ 9 := by
  have hs : (distinct u).filter Coordinate ⊆ (List.range 9).map (fun j => 2^j) := by
    intro w hw
    obtain ⟨_, hc⟩ := List.mem_filter.mp hw
    obtain ⟨j, hj, he⟩ := coordinate_iff.mp hc
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, he.symm⟩
  have hn : ((distinct u).filter Coordinate).Nodup :=
    List.Pairwise.filter _ (distinct_nodup u)
  simpa only [taps, List.length_map, List.length_range] using hn.length_le_of_subset hs

/-- A 23-request XOR side of cost at most twelve necessarily has this profile.
    Repeats means excess occurrences; no multiplicity restriction is assumed. -/
theorem cheap_profile {u : Fin 23 → Nat} {P : SLP}
    (h : Computes 9 P (fun x => ∃ t, u t = x)) (hc : P.length ≤ 12) :
    2 ≤ repeats u ∧ 11 ≤ repeats u + taps u := by
  have hw := cost_wire h
  have ht := taps_upper u
  omega

end Mission53

#print axioms Mission53.noncoordinate_demand
#print axioms Mission53.cost_wire
#print axioms Mission53.taps_upper
#print axioms Mission53.cheap_profile
