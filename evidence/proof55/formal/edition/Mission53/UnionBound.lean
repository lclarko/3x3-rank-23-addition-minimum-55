module
public import Mission53.Original

/-! Mask-based reductions between all-length outside-count bounds. No activity,
nonzero-slot or distinctness assumption participates in the double count. -/
@[expose] public section
namespace Mission53.RR.Union
open AddLB
set_option exponentiation.threshold 1024

/-- Encode a finite point set by its membership bits. Duplicates are harmless. -/
def mask : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| mask xs

theorem mask_bit (S : List Nat) (x : Nat) : (mask S).testBit x = true ↔ x ∈ S := by
  induction S with
  | nil => simp [mask]
  | cons a S ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl

def contains (S T : List Nat) : Bool := (mask S &&& mask T) == mask S

def unionMask : List (List Nat × Nat) → Nat
  | [] => 0
  | e :: ts => mask e.1 ||| unionMask ts

private def total {α : Type} (L : List α) (f : α → Nat) : Nat := (L.map f).sum

/-- A zero threshold, one stronger containing set, or a covering family with
    enough summed lower bounds is a sufficient arithmetic reduction. -/
def good (S : List Nat) (r : Nat) (ts : List (List Nat × Nat)) : Bool :=
  (r == 0) ||
    ts.any (fun e => contains S e.1 && decide (r ≤ e.2)) ||
    (decide (2 ≤ ts.length) && ts.all (fun e => contains S e.1) &&
      ((unionMask ts &&& (2^512-1)) == 2^512-1) &&
      decide ((ts.length-1)*(r-1) < (ts.map (fun e => e.2)).sum))

private theorem contains_sound {S T : List Nat} (h : contains S T = true) : S ⊆ T := by
  intro x hx
  have he : mask S &&& mask T = mask S := by simpa only [contains, beq_iff_eq] using h
  have hb := congrArg (fun a => a.testBit x) he
  rw [Nat.testBit_and, (mask_bit S x).mpr hx] at hb
  exact (mask_bit T x).mp (by simpa using hb)

private theorem union_bit (ts : List (List Nat × Nat)) (x : Nat) :
    (unionMask ts).testBit x = true ↔ ∃ e ∈ ts, x ∈ e.1 := by
  induction ts with
  | nil => simp [unionMask]
  | cons e ts ih => simp [unionMask, Nat.testBit_or, mask_bit, ih]

private theorem cover_sound {ts : List (List Nat × Nat)}
    (h : ((unionMask ts &&& (2^512-1)) == 2^512-1) = true) {x : Nat} (hx : x < 512) :
    ∃ e ∈ ts, x ∈ e.1 := by
  apply (union_bit ts x).mp
  have he : unionMask ts &&& (2^512-1) = 2^512-1 := by
    simpa only [beq_iff_eq] using h
  have hb := congrArg (fun a => a.testBit x) he
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at hb
  have hx' : decide (x < 512) = true := decide_eq_true hx
  simpa only [hx', Bool.and_true] using hb

private theorem total_nil {α : Type} (f : α → Nat) : total [] f = 0 := rfl
private theorem total_cons {α : Type} (a : α) (L : List α) (f : α → Nat) :
    total (a :: L) f = f a + total L f := rfl

private theorem total_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) : total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem total_const {α : Type} (L : List α) (c : Nat) :
    total L (fun _ => c) = L.length*c := by
  induction L with
  | nil => simp [total]
  | cons a L ih => rw [total_cons, ih]; simp [Nat.succ_mul, Nat.add_comm]

private theorem total_add {α : Type} (L : List α) (f g : α → Nat) :
    total L (fun a => f a + g a) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [total_cons, ih]; omega

private theorem total_mul {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    total L (fun a => c*f a) = c*total L f := by
  induction L with
  | nil => simp [total]
  | cons a L ih => rw [total_cons, ih, total_cons, Nat.mul_add]

private theorem total_swap {α β : Type} (L : List α) (M : List β) (f : α → β → Nat) :
    total L (fun a => total M (f a)) = total M (fun b => total L (fun a => f a b)) := by
  induction L with
  | nil =>
    change 0 = total M (fun _ => 0)
    rw [total_const, Nat.mul_zero]
  | cons a L ih => simp only [total_cons, ih, total_add]

private theorem total_except {α : Type} (L : List α) (f : α → Nat)
    (hb : ∀ a ∈ L, f a ≤ 1) (hz : ∃ a ∈ L, f a = 0) : total L f ≤ L.length-1 := by
  induction L with
  | nil => obtain ⟨a,ha,_⟩ := hz; contradiction
  | cons a L ih =>
    obtain ⟨b,hbL,hb0⟩ := hz
    rcases List.mem_cons.mp hbL with he | hm
    · have ha0 : f a = 0 := he ▸ hb0
      have ht := total_le L f (fun _ => 1) (fun b hb' => hb b (List.mem_cons_of_mem a hb'))
      rw [total_const] at ht
      simp only [total_cons, ha0, Nat.zero_add, List.length_cons, Nat.add_sub_cancel]
      simpa using ht
    · have ht := ih (fun b hb' => hb b (List.mem_cons_of_mem a hb')) ⟨b,hm,hb0⟩
      have ha := hb a List.mem_cons_self
      have hp := List.length_pos_of_mem hm
      rw [total_cons]
      simp only [List.length_cons]
      omega

private def indicator (S : List Nat) (x : Nat) : Nat := if x ∈ S then 0 else 1

private theorem indicator_bound (S : List Nat) (x : Nat) : indicator S x ≤ 1 := by
  unfold indicator; split <;> omega

private theorem outside_total {n : Nat} (S : List Nat) (u : Fin n → Nat) :
    outsideCount S u = total (List.finRange n) (fun t => indicator S (u t)) := by
  unfold outsideCount
  have aux (L : List (Fin n)) : (L.filter (fun i => decide (u i ∉ S))).length =
      total L (fun t => indicator S (u t)) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases hm : u a ∈ S
      · have he : decide (u a ∉ S) = false := by simp [hm]
        have ha : indicator S (u a) = 0 := by simp [indicator, hm]
        simp only [List.filter_cons, he, Bool.false_eq_true, ite_false, total_cons, ha, Nat.zero_add, ih]
      · have he : decide (u a ∉ S) = true := by simp [hm]
        have ha : indicator S (u a) = 1 := by simp [indicator, hm]
        simp only [List.filter_cons, he, ↓reduceIte, total_cons, ha, List.length_cons, ih]
        omega
  exact aux _

private theorem outside_mono {n : Nat} {S T : List Nat} (h : S ⊆ T) (u : Fin n → Nat) :
    outsideCount T u ≤ outsideCount S u := by
  rw [outside_total, outside_total]
  apply total_le
  intro t _
  by_cases hm : u t ∈ S
  · simp [indicator, hm, h hm]
  · have hs : indicator S (u t) = 1 := by simp [indicator, hm]
    rw [hs]
    exact indicator_bound T (u t)


/-- Summing outside counts over a covering family loses at least one count
    at every point, and loses every count at points of the common subset. -/
theorem family_outside {n : Nat} (S : List Nat) (ts : List (List Nat × Nat))
    (hc : ∀ e ∈ ts, S ⊆ e.1)
    (hv : ∀ x, x < 512 → ∃ e ∈ ts, x ∈ e.1)
    (u : Fin n → Nat) (hu : ∀ t, u t < 512) :
    (ts.map (fun e => outsideCount e.1 u)).sum ≤ (ts.length-1)*outsideCount S u := by
  have point (x : Nat) (hx : x < 512) :
      total ts (fun e => indicator e.1 x) ≤ (ts.length-1)*indicator S x := by
    by_cases hm : x ∈ S
    · have hz := total_le ts (fun e => indicator e.1 x) (fun _ => 0)
        (fun e he => by simp [indicator, hc e he hm])
      rw [total_const, Nat.mul_zero] at hz
      simpa only [indicator, ite_eq_left hm, Nat.mul_zero] using hz
    · have hs : indicator S x = 1 := by simp [indicator, hm]
      rw [hs, Nat.mul_one]
      obtain ⟨e,he,hxT⟩ := hv x hx
      apply total_except ts _ (fun e _ => indicator_bound e.1 x)
      exact ⟨e,he,by simp [indicator, hxT]⟩
  change total ts (fun e => outsideCount e.1 u) ≤ _
  calc
    _ = total ts (fun e => total (List.finRange n) (fun t => indicator e.1 (u t))) := by
      apply congrArg (total ts)
      funext e
      exact outside_total e.1 u
    _ = total (List.finRange n) (fun t => total ts (fun e => indicator e.1 (u t))) :=
      total_swap ts (List.finRange n) (fun e t => indicator e.1 (u t))
    _ ≤ total (List.finRange n) (fun t => (ts.length-1)*indicator S (u t)) :=
      total_le _ _ _ (fun t _ => point (u t) (hu t))
    _ = (ts.length-1)*outsideCount S u := by rw [total_mul, ← outside_total]

/-- Every success of good is justified by all-length counting alone. -/
theorem derive (S : List Nat) (r : Nat) (ts : List (List Nat × Nat))
    (ok : good S r ts = true) (facts : ∀ e ∈ ts, Fact e.1 e.2) : Fact S r := by
  unfold good at ok
  rcases (Bool.or_eq_true _ _).mp ok with first | family
  · rcases (Bool.or_eq_true _ _).mp first with zero | single
    · have hr : r = 0 := by simpa only [beq_iff_eq] using zero
      subst r
      intro n u v w hd
      exact Nat.zero_le _
    · obtain ⟨e,he,hs⟩ := List.any_eq_true.mp single
      obtain ⟨hc,hr⟩ := (Bool.and_eq_true _ _).mp hs
      have hr' : r ≤ e.2 := of_decide_eq_true hr
      intro n u v w hd
      exact Nat.le_trans hr' (Nat.le_trans (facts e he n u v w hd)
        (outside_mono (contains_sound hc) u))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at family
    obtain ⟨⟨⟨hm,hc⟩,hv⟩,ha⟩ := family
    intro n u v w hd
    have bound := family_outside S ts (fun e he => contains_sound (hc e he))
      (fun x hx => cover_sound hv hx) u (fun t => (hd.1 t).1)
    have lower : total ts (fun e => e.2) ≤ total ts (fun e => outsideCount e.1 u) :=
      total_le ts _ _ (fun e he => facts e he n u v w hd)
    apply Decidable.byContradiction
    intro small
    have hs : outsideCount S u ≤ r-1 := by omega
    have mul := Nat.mul_le_mul_left (ts.length-1) hs
    change total ts (fun e => outsideCount e.1 u) ≤ _ at bound
    change (ts.length-1)*(r-1) < total ts (fun e => e.2) at ha
    omega

end Mission53.RR.Union

#print axioms Mission53.RR.Union.mask_bit
#print axioms Mission53.RR.Union.family_outside
#print axioms Mission53.RR.Union.derive
