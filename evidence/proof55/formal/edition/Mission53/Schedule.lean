module
public import Mission53.Wires
public import Mission53.Split

/-! Canonical wire scheduling. This order takes the greatest singleton and
least helper. Finite generation may reschedule the same values in a different order. -/
@[expose] public section
namespace Mission53
open AddLB

def BankKnown (K : List Nat) (w : Nat) : Prop := Coordinate w = true ∨ w ∈ K

def Target {n : Nat} (u : Fin n → Nat) (w : Nat) : Prop := ∃ i, u i = w

def Mandatory {n : Nat} (u : Fin n → Nat) (w : Nat) : Prop :=
  ∃ i j, i ≠ j ∧ u i = w ∧ u j = w

def Reachable (K : List Nat) (w : Nat) : Prop :=
  w ≠ 0 ∧ ¬ BankKnown K w ∧
    ∃ a b, BankKnown K a ∧ BankKnown K b ∧ a ^^^ b = w

def Eligible (W K : List Nat) (w : Nat) : Prop := w ∈ W ∧ Reachable K w

/-- Any reachable mandatory value is permitted. Otherwise take the largest
reachable singleton target, and otherwise the least reachable nontarget helper. -/
def CanonicalStep {n : Nat} (u : Fin n → Nat) (W K : List Nat) (w : Nat) : Prop :=
  Eligible W K w ∧
    (Mandatory u w ∨
      ((¬ ∃ v, Eligible W K v ∧ Mandatory u v) ∧ Target u w ∧
        ∀ v, Eligible W K v → Target u v → v ≤ w) ∨
      ((¬ ∃ v, Eligible W K v ∧ Target u v) ∧ ¬ Target u w ∧
        ∀ v, Eligible W K v → ¬ Target u v → w ≤ v))

/-- A finite run stops precisely when all demanded labels have become available. -/
inductive CanonicalRun {n : Nat} (u : Fin n → Nat) (W : List Nat) :
    List Nat → List Nat → Prop where
  | done {K} : (∀ i, BankKnown K (u i)) → CanonicalRun u W K []
  | step {K w tail} : (¬ ∀ i, BankKnown K (u i)) →
      CanonicalStep u W K w → CanonicalRun u W (w :: K) tail →
      CanonicalRun u W K (w :: tail)

/-- Explicit bounded canonical-bank certificate. W is a finite set represented
by a duplicate-free list; all nonunit target labels are covered, and the run
uses at most budget fresh XOR steps. There is no implicit SLP premise here. -/
def Scheduled {n : Nat} (u : Fin n → Nat) (budget : Nat) : Prop :=
  ∃ W : List Nat, W.Nodup ∧ W.length ≤ budget ∧
    (∀ w, w ∈ W → w ≠ 0 ∧ w < 512 ∧ Coordinate w = false) ∧
    (∀ i, Coordinate (u i) = true ∨ u i ∈ W) ∧
    ∃ steps : List Nat, steps.length ≤ budget ∧ CanonicalRun u W [] steps

private theorem coord_iff {w : Nat} :
    Coordinate w = true ↔ ∃ j, j < 9 ∧ w = 2^j := by simp [Coordinate]

private def gateWords : SLP → List Nat
  | [] => []
  | (a,b) :: R => (val 9 R a ^^^ val 9 R b) :: gateWords R

private theorem gateWords_length (P : SLP) : (gateWords P).length = P.length := by
  induction P with
  | nil => rfl
  | cons g P ih => obtain ⟨a,b⟩ := g; simp [gateWords, ih]

private theorem gateWords_bounded (P : SLP) (wf : WF 9 P) :
    ∀ w, w ∈ gateWords P → w < 512 := by
  induction P with
  | nil => simp [gateWords]
  | cons g P ih =>
    obtain ⟨a,b⟩ := g
    intro w hw
    rcases List.mem_cons.mp hw with he | hm
    · have hb := mask_size ((a,b) :: P) wf (9 + P.length) (by simp)
      rw [val_head] at hb
      exact he ▸ hb
    · exact ih wf.2.2 w hm

private theorem value_location (P : SLP) {v : Nat} (hv : v < 9 + P.length) :
    Coordinate (val 9 P v) = true ∨ val 9 P v ∈ gateWords P := by
  induction P with
  | nil =>
    left
    have hv9 : v < 9 := by simpa using hv
    exact coord_iff.mpr ⟨v, hv9, val_input 9 [] hv9⟩
  | cons g P ih =>
    obtain ⟨a,b⟩ := g
    by_cases he : v = 9 + P.length
    · right; subst v; simp [gateWords, val_head]
    · have hv' : v < 9 + P.length := by simp only [List.length_cons] at hv; omega
      rw [val_cons_lt 9 a b P hv']
      rcases ih hv' with hc | hm
      · exact Or.inl hc
      · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem program_progress (P : SLP) (hwf : WF 9 P) (K : List Nat) :
    (∀ w, w ∈ gateWords P → w ≠ 0 → BankKnown K w) ∨
    ∃ w, w ∈ gateWords P ∧ Reachable K w := by
  induction P with
  | nil => left; simp [gateWords]
  | cons g P ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hwf⟩ := hwf
    rcases ih hwf with hall | hprogress
    · have havail : ∀ v, v < 9 + P.length → val 9 P v ≠ 0 → BankKnown K (val 9 P v) := by
        intro v hv hn
        rcases value_location P hv with hc | hm
        · exact Or.inl hc
        · exact hall _ hm hn
      let w := val 9 P a ^^^ val 9 P b
      by_cases hn : w = 0
      · left
        intro x hx hx0
        rcases List.mem_cons.mp hx with he | hm
        · exact False.elim (hx0 (he ▸ hn))
        · exact hall x hm hx0
      · by_cases hk : BankKnown K w
        · left
          intro x hx hx0
          rcases List.mem_cons.mp hx with he | hm
          · exact he ▸ hk
          · exact hall x hm hx0
        · right
          have hna : val 9 P a ≠ 0 := by
            intro hz
            have he : w = val 9 P b := by simp [w, hz]
            exact hk (he ▸ havail b hb (fun hz => hn (he.trans hz)))
          have hnb : val 9 P b ≠ 0 := by
            intro hz
            have he : w = val 9 P a := by simp [w, hz]
            exact hk (he ▸ havail a ha (fun hz => hn (he.trans hz)))
          exact ⟨w, List.mem_cons_self, hn, hk,
            val 9 P a, val 9 P b, havail a ha hna, havail b hb hnb, rfl⟩
    · right
      obtain ⟨w,hw,hr⟩ := hprogress
      exact ⟨w, List.mem_cons_of_mem _ hw, hr⟩


/-- Progress remains available after any choices of previously built wires. -/
def BankProgress (W : List Nat) : Prop :=
  ∀ K : List Nat, (∀ w, w ∈ W → BankKnown K w) ∨ ∃ w, Eligible W K w

private theorem predicate_max (W : List Nat) (p : Nat → Prop)
    (hex : ∃ w, w ∈ W ∧ p w) : ∃ w, w ∈ W ∧ p w ∧ ∀ v, v ∈ W → p v → v ≤ w := by
  classical
  let L := W.filter (fun w => decide (p w))
  have hn : L ≠ [] := by
    obtain ⟨w, hw, hp⟩ := hex
    intro he
    have hm : w ∈ L := by simp [L, hw, hp]
    simp [he] at hm
  cases he : L.max? with
  | none => exact False.elim (hn (List.max?_eq_none_iff.mp he))
  | some w =>
    obtain ⟨hw, hmax⟩ := List.max?_eq_some_iff.mp he
    have hp : w ∈ W ∧ p w := by simpa [L] using hw
    refine ⟨w, hp.1, hp.2, fun v hv h => hmax v ?_⟩
    simp [L, hv, h]

private theorem predicate_min (W : List Nat) (p : Nat → Prop)
    (hex : ∃ w, w ∈ W ∧ p w) : ∃ w, w ∈ W ∧ p w ∧ ∀ v, v ∈ W → p v → w ≤ v := by
  classical
  let L := W.filter (fun w => decide (p w))
  have hn : L ≠ [] := by
    obtain ⟨w, hw, hp⟩ := hex
    intro he
    have hm : w ∈ L := by simp [L, hw, hp]
    simp [he] at hm
  cases he : L.min? with
  | none => exact False.elim (hn (List.min?_eq_none_iff.mp he))
  | some w =>
    obtain ⟨hw, hmin⟩ := List.min?_eq_some_iff.mp he
    have hp : w ∈ W ∧ p w := by simpa [L] using hw
    refine ⟨w, hp.1, hp.2, fun v hv h => hmin v ?_⟩
    simp [L, hv, h]

/-- The stated priorities always admit a step when some W-value is reachable. -/
theorem canonical_choice {n : Nat} (u : Fin n → Nat) (W K : List Nat)
    (hex : ∃ w, Eligible W K w) : ∃ w, CanonicalStep u W K w := by
  classical
  by_cases hm : ∃ w, Eligible W K w ∧ Mandatory u w
  · obtain ⟨w, he, hm⟩ := hm
    exact ⟨w, he, Or.inl hm⟩
  · by_cases ht : ∃ w, Eligible W K w ∧ Target u w
    · obtain ⟨w, hw, hp, hmax⟩ := predicate_max W
        (fun w => Reachable K w ∧ Target u w)
        (by obtain ⟨w, he, ht⟩ := ht; exact ⟨w, he.1, he.2, ht⟩)
      exact ⟨w, ⟨hw, hp.1⟩, Or.inr (Or.inl
        ⟨hm, hp.2, fun v hv hvT => hmax v hv.1 ⟨hv.2,hvT⟩⟩)⟩
    · obtain ⟨w, hw, hp, hmin⟩ := predicate_min W
        (fun w => Reachable K w ∧ ¬ Target u w)
        (by obtain ⟨w, he⟩ := hex
            exact ⟨w, he.1, he.2, fun ht' => ht ⟨w, he, ht'⟩⟩)
      exact ⟨w, ⟨hw, hp.1⟩, Or.inr (Or.inr
        ⟨ht, hp.2, fun v hv hvT => hmin v hv.1 ⟨hv.2,hvT⟩⟩)⟩

private theorem known_cons {K : List Nat} {v w : Nat} (h : BankKnown K v) :
    BankKnown (w :: K) v := by
  rcases h with hc | hm
  · exact Or.inl hc
  · exact Or.inr (List.mem_cons_of_mem w hm)

/-- Any prefix can be completed canonically. R may be any finite list covering
    all still-missing W-values; one fresh choice removes one member of R.
    In particular this holds after ANY reachable mandatory choice. -/
theorem canonical_completion {n : Nat} (u : Fin n → Nat) (W : List Nat)
    (hp : BankProgress W) (hc : ∀ i, Coordinate (u i) = true ∨ u i ∈ W)
    (R K : List Nat) (hr : ∀ w, w ∈ W → ¬ BankKnown K w → w ∈ R) :
    ∃ steps, steps.length ≤ R.length ∧ CanonicalRun u W K steps := by
  classical
  by_cases hd : ∀ i, BankKnown K (u i)
  · exact ⟨[], Nat.zero_le _, CanonicalRun.done hd⟩
  · have he : ∃ w, Eligible W K w := by
      rcases hp K with hall | he
      · apply False.elim
        apply hd
        intro i
        rcases hc i with hu | hw
        · exact Or.inl hu
        · exact hall _ hw
      · exact he
    obtain ⟨w, hs⟩ := canonical_choice u W K he
    have hwR : w ∈ R := hr w hs.1.1 hs.1.2.2.1
    have hr' : ∀ v, v ∈ W → ¬ BankKnown (w :: K) v → v ∈ R.erase w := by
      intro v hv hnk
      have hnot : ¬ BankKnown K v := fun hk => hnk (known_cons hk)
      have hne : v ≠ w := by
        intro hvw
        apply hnk
        exact Or.inr (by simp [hvw])
      exact (List.mem_erase_of_ne hne).mpr (hr v hv hnot)
    obtain ⟨tail, hlen, hrun⟩ := canonical_completion u W hp hc (R.erase w) (w :: K) hr'
    refine ⟨w :: tail, ?_, CanonicalRun.step hd hs hrun⟩
    have hl := List.length_erase_of_mem hwR
    have hpos := List.length_pos_of_mem hwR
    simp only [List.length_cons]
    omega
termination_by R.length
decreasing_by
  have hl := List.length_erase_of_mem hwR
  have hpos := List.length_pos_of_mem hwR
  omega


private def programBank (P : SLP) : List Nat :=
  ((gateWords P).filter (fun w => decide (w ≠ 0) && !(Coordinate w))).eraseDups

private theorem dedup_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups, List.mem_filter]
    · exact dedup_nodup (xs.filter (fun b => !b == a))
termination_by xs.length
decreasing_by
  have hf := List.length_filter_le (fun b => !b == a) xs
  simp only [List.length_cons]
  omega

private theorem bank_mem {P : SLP} {w : Nat} : w ∈ programBank P ↔
    w ∈ gateWords P ∧ w ≠ 0 ∧ Coordinate w = false := by
  simp [programBank, Bool.and_eq_true]

private theorem coordinate_false {w : Nat} (h : ¬ Coordinate w = true) :
    Coordinate w = false := by
  cases he : Coordinate w with
  | false => rfl
  | true => exact False.elim (h he)

private theorem programBank_progress (P : SLP) (hwf : WF 9 P) :
    BankProgress (programBank P) := by
  intro K
  rcases program_progress P hwf K with hall | hp
  · left
    intro w hw
    have hm := bank_mem.mp hw
    exact hall w hm.1 hm.2.1
  · right
    obtain ⟨w, hw, hr⟩ := hp
    have hc : Coordinate w = false := coordinate_false
      (fun hc => hr.2.1 (Or.inl hc))
    exact ⟨w, bank_mem.mpr ⟨hw, hr.1, hc⟩, hr⟩

/-- Every short XOR program with nonzero demands has an explicit canonical bank
certificate. Its final allowed wire set is precisely the distinct nonzero,
noncoordinate gate outputs of P, and every priority choice admits continuation. -/
theorem schedule_of_computes {n : Nat} {u : Fin n → Nat} {P : SLP} {budget : Nat}
    (hnz : ∀ i, u i ≠ 0) (h : Computes 9 P (fun x => ∃ i, u i = x))
    (le : P.length ≤ budget) : Scheduled u budget := by
  have hnodup : (programBank P).Nodup := dedup_nodup _
  have hsub : programBank P ⊆ gateWords P := by
    intro w hw
    exact (bank_mem.mp hw).1
  have hlen : (programBank P).length ≤ budget := by
    have hl := hnodup.length_le_of_subset hsub
    rw [gateWords_length] at hl
    omega
  have hc : ∀ i, Coordinate (u i) = true ∨ u i ∈ programBank P := by
    intro i
    obtain ⟨v, hv, he⟩ := h.2 (u i) ⟨i, rfl⟩
    have hl := value_location P hv
    rw [he] at hl
    rcases hl with hcoord | hgate
    · exact Or.inl hcoord
    · by_cases hcoord : Coordinate (u i) = true
      · exact Or.inl hcoord
      · exact Or.inr (bank_mem.mpr ⟨hgate, hnz i, coordinate_false hcoord⟩)
  obtain ⟨steps, hslen, hsrun⟩ := canonical_completion u (programBank P)
    (programBank_progress P h.1) hc (programBank P) []
    (fun _ hw _ => hw)
  refine ⟨programBank P, hnodup, hlen, ?_, hc, steps, Nat.le_trans hslen hlen, hsrun⟩
  intro w hw
  have hm := bank_mem.mp hw
  exact ⟨hm.2.1, gateWords_bounded P h.1 w hm.1, hm.2.2⟩

/-- Every reachable mandatory choice, without a tie-break restriction, has a
    canonical completion within the wire-set budget. -/
theorem mandatory_choice_completes {n : Nat} (u : Fin n → Nat) (W K : List Nat)
    (hp : BankProgress W) (hc : ∀ i, Coordinate (u i) = true ∨ u i ∈ W)
    (w : Nat) (he : Eligible W K w) (hm : Mandatory u w) :
    ∃ tail, (w :: tail).length ≤ W.length ∧ CanonicalRun u W K (w :: tail) := by
  have hr : ∀ v, v ∈ W → ¬ BankKnown (w :: K) v → v ∈ W.erase w := by
    intro v hv hnk
    have hne : v ≠ w := by
      intro hvw
      exact hnk (Or.inr (by simp [hvw]))
    exact (List.mem_erase_of_ne hne).mpr hv
  obtain ⟨tail, hlen, hrun⟩ := canonical_completion u W hp hc (W.erase w) (w :: K) hr
  have hd : ¬ ∀ i, BankKnown K (u i) := by
    intro hall
    obtain ⟨i, _, _, hi, _⟩ := hm
    have hk := hall i
    rw [hi] at hk
    exact he.2.2.1 hk
  refine ⟨tail, ?_, CanonicalRun.step hd ⟨he, Or.inl hm⟩ hrun⟩
  have hl := List.length_erase_of_mem he.1
  have hpos := List.length_pos_of_mem he.1
  simp only [List.length_cons]
  omega

end Mission53

#print axioms Mission53.canonical_choice
#print axioms Mission53.canonical_completion
#print axioms Mission53.mandatory_choice_completes
#print axioms Mission53.schedule_of_computes
