module
public import Mission53.CoverFrame
public import Mission53.QData
/-!
The complement of the 321 condition space is supported on coordinates
1, 2, 4, 5, 6. The omitted pivot coordinates are 0, 3, 7 and 8.
-/
@[expose] public section
namespace Mission53.RR.Q321
open AddLB Reduction
set_option maxRecDepth 16000
set_option maxHeartbeats 50000000

def pivot : List Nat := [1,10,160,306]
def red (x : Nat) : Nat :=
  x ^^^ (if x.testBit 0 then 1 else 0) ^^^ (if x.testBit 3 then 10 else 0) ^^^
  (if x.testBit 7 then 160 else 0) ^^^ (if x.testBit 8 then 306 else 0)

theorem literal : (row 321).basis = pivot ∧ (row 321).lower = 18 := by decide +kernel

theorem canonical : ∀ x : Fin 512,
    (red x.val = 0 ↔ x.val ∈ spanWords pivot) ∧
    (red x.val ≠ 0 → red x.val ∈ choices) ∧ (x.val ^^^ red x.val) ∈ spanWords pivot := by
  decide +kernel

def proj (W : List Nat) := (W.map red).filter (fun x => x != 0)
def raw {n : Nat} (u : Fin n → Nat) := proj (words u)

theorem projected_count {n : Nat} (u : Fin n → Nat) (T : List Nat) :
    ((words u).filter (fun x => decide (x ∉ T))).length = outsideCount T u := by
  rw [Proper.ordered,List.filter_map,List.length_map]
  rfl

theorem below {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) :
    ∀ x ∈ words u, x < 512 := by
  rw [Proper.ordered]
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact (hd.1 t).1

theorem raw_length {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) :
    (raw u).length = outsideCount (space 321) u := by
  rw [← projected_count,raw,proj,List.filter_map,List.length_map,space,literal.1]
  congr 1
  apply List.filter_congr
  intro x hx
  have eq : red x = 0 ↔ x ∈ spanWords pivot := (canonical ⟨x,below hd _ hx⟩).1
  apply Bool.eq_iff_iff.mpr
  simp [eq]

theorem raw_valid {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) :
    raw u ⊆ choices := by
  intro x hx
  obtain ⟨mem,nz⟩ := List.mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact (canonical ⟨y,below hd _ hy⟩).2.1 (by simpa using nz)

theorem dot_red {q x : Nat} (hx : x < 512)
    (a : ∀ y ∈ pivot, dot q y = false) : dot q (red x) = dot q x := by
  have zero := table_ann_span pivot q a _ (canonical ⟨x,hx⟩).2.2
  change dot q (x ^^^ red x) = false at zero
  rw [dot_xor_right] at zero
  cases q0 : dot q (red x) <;> cases q1 : dot q x <;> simp_all

theorem read_slots {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (M : List Nat) (hp : (raw u).Perm M) :
    ∀ x ∈ M, ∃ p, p < n ∧ ∀ q, q < 512 → (∀ y ∈ pivot, dot q y = false) →
      dot q (ofFin u p) = dot q x := by
  intro x hx
  have h := (List.mem_filter.mp (hp.mem_iff.mpr hx)).1
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have lt := below hd y hy
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hy
  exact ⟨p,List.mem_range.mp hp',fun _ _ a => (dot_red lt a).symm⟩

theorem read_hits {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (M : List Nat) (hp : (raw u).Perm M) :
    ∀ q, q < 512 → (∀ y ∈ pivot, dot q y = false) →
    (M.filter (dot q)).length = ((List.range n).filter (fun i => dot q (ofFin u i))).length := by
  intro q _ a
  rw [← List.countP_eq_length_filter,← hp.countP_eq,List.countP_eq_length_filter]
  have eq : ((raw u).filter (dot q)).length = ((words u).filter (dot q)).length := by
    rw [raw,proj,List.filter_filter,List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    have hd' := dot_red (below hd x hx) a
    change (dot q (red x) && (red x != 0)) = dot q x
    by_cases he : red x = 0
    · rw [← hd',he,dot_zero_right]
      rfl
    · simp [he,hd']
  rw [eq,words,List.filter_map,List.length_map]
  rfl

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.raw_length
#print axioms Mission53.RR.Q321.read_slots
#print axioms Mission53.RR.Q321.read_hits
