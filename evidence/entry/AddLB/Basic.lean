module
/-! # AddLB.Basic: Init-only helpers

Vectors over F2 are `Nat` bit masks (coordinate `i` is `testBit i`, addition is `^^^`, the unit vector `e_i` is
`2 ^ i`). This module has the finite XOR sums used everywhere:

* `xsum f n`  : the parity `f 0 ^^ ... ^^ f (n-1)` (a sum over F2 of bits);
* `bsum f n`  : the `n`-bit mask with coordinates `f 0, ..., f (n-1)`;
* `phiG V S j m` : the mask `XOR_{c<m} [bit j of V c] * S c` (the pairing used in the transposition proof);
* `cnt reg m` : the number of `c < m` with `reg c ≠ none` (the potential used for the gate count).

No imports beyond Lean's prelude. -/
@[expose] public section

namespace AddLB

/-! ## Point update -/

/-- point update of a function on `Nat` -/
def upd {α : Type} (f : Nat → α) (c : Nat) (x : α) : Nat → α := fun y => if y = c then x else f y

theorem upd_same {α : Type} (f : Nat → α) (c : Nat) (x : α) : upd f c x c = x := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {c y : Nat} (x : α) (h : y ≠ c) : upd f c x y = f y := by
  simp [upd, h]

/-! ## Parity sums of bits -/

/-- the parity (sum over F2) of `f 0, ..., f (n-1)` -/
def xsum (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xsum f n) (f n)

theorem xsum_congr {f g : Nat → Bool} : ∀ {n : Nat}, (∀ t, t < n → f t = g t) → xsum f n = xsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [xsum]
    rw [xsum_congr (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]

/-- a parity that is `true` has a `true` term -/
theorem exists_of_xsum {f : Nat → Bool} : ∀ {n : Nat}, xsum f n = true → ∃ t, t < n ∧ f t = true
  | 0, h => by simp [xsum] at h
  | n + 1, h => by
    simp only [xsum] at h
    cases hf : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hf⟩
    | false =>
      rw [hf, Bool.xor_false] at h
      obtain ⟨t, ht, hft⟩ := exists_of_xsum h
      exact ⟨t, Nat.lt_succ_of_lt ht, hft⟩

/-! ## Masks from coordinates -/

/-- the `n`-bit mask with coordinates `f 0, ..., f (n-1)` -/
def bsum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum f n ^^^ (if f n then 2 ^ n else 0)

theorem testBit_ite_pow (b : Bool) (n j : Nat) :
    (if b then 2 ^ n else 0).testBit j = (b && decide (n = j)) := by
  cases b <;> simp [Nat.testBit_two_pow]

theorem testBit_bsum (f : Nat → Bool) : ∀ (n j : Nat), (bsum f n).testBit j = (decide (j < n) && f j)
  | 0, j => by simp [bsum]
  | n + 1, j => by
    simp only [bsum, Nat.testBit_xor, testBit_bsum f n j, testBit_ite_pow]
    by_cases h : j = n
    · subst h
      simp
    · have h1 : decide (n = j) = false := by simp; omega
      have h2 : decide (j < n + 1) = decide (j < n) := by
        by_cases h3 : j < n
        · simp [h3]; omega
        · simp [h3]; omega
      rw [h1, h2]
      simp

theorem bsum_lt (f : Nat → Bool) (n : Nat) : bsum f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_bsum]
  have : decide (i < n) = false := by simp; omega
  rw [this]
  rfl

/-- a mask below `2 ^ n` is the `bsum` of its first `n` bits -/
theorem bsum_testBit {x n : Nat} (hx : x < 2 ^ n) : bsum (fun i => x.testBit i) n = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bsum]
  by_cases h : j < n
  · simp [h]
  · have hj : x.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, hj]

theorem bsum_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = g i) : bsum f n = bsum g n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bsum, testBit_bsum]
  by_cases hj : j < n
  · simp [hj, h j hj]
  · simp [hj]

/-- a nonzero mask has a set bit below its width -/
theorem bsum_ne_zero_of {f : Nat → Bool} {n t : Nat} (ht : t < n) (hf : f t = true) : bsum f n ≠ 0 := by
  intro h0
  have := testBit_bsum f n t
  rw [h0, Nat.zero_testBit] at this
  simp [ht, hf] at this

/-! ## XOR helpers -/

theorem ite_xor_mask (b1 b2 : Bool) (X : Nat) :
    (if (b1 ^^ b2) then X else 0) = (if b1 then X else 0) ^^^ (if b2 then X else 0) := by
  cases b1 <;> cases b2 <;> simp

theorem ite_mask_xor (b : Bool) (X Y : Nat) :
    (if b then X ^^^ Y else 0) = (if b then X else 0) ^^^ (if b then Y else 0) := by
  cases b <;> simp

/-! ## The pairing `phiG` -/

/-- `phiG V S j m = XOR_{c<m} [bit j of V c] * S c` -/
def phiG (V S : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => phiG V S j m ^^^ (if (V m).testBit j then S m else 0)

theorem phiG_congr {V V' S S' : Nat → Nat} (j : Nat) :
    ∀ {m : Nat}, (∀ c, c < m → V c = V' c) → (∀ c, c < m → S c = S' c) → phiG V S j m = phiG V' S' j m
  | 0, _, _ => rfl
  | m + 1, hV, hS => by
    simp only [phiG]
    rw [phiG_congr j (fun c hc => hV c (Nat.lt_succ_of_lt hc)) (fun c hc => hS c (Nat.lt_succ_of_lt hc)),
      hV m (Nat.lt_succ_self m), hS m (Nat.lt_succ_self m)]

theorem phiG_zero (V : Nat → Nat) (j : Nat) : ∀ m, phiG V (fun _ => 0) j m = 0
  | 0 => rfl
  | m + 1 => by
    simp only [phiG, phiG_zero V j m]
    split <;> rfl

/-- adding `X` to the entry `c` of `S` adds `[c < m ∧ bit j of V c] * X` to the pairing -/
theorem phiG_upd (V S : Nat → Nat) (j c X : Nat) : ∀ m,
    phiG V (upd S c (S c ^^^ X)) j m = phiG V S j m ^^^ (if c < m ∧ (V c).testBit j = true then X else 0)
  | 0 => by simp [phiG]
  | m + 1 => by
    simp only [phiG]
    rw [phiG_upd V S j c X m]
    by_cases hmc : m = c
    · subst hmc
      rw [upd_same]
      have h1 : ¬ (m < m ∧ (V m).testBit j = true) := fun h => Nat.lt_irrefl m h.1
      rw [if_neg h1]
      by_cases hb : (V m).testBit j = true
      · have h2 : m < m + 1 ∧ (V m).testBit j = true := ⟨Nat.lt_succ_self m, hb⟩
        rw [if_pos hb, if_pos hb, if_pos h2]
        simp only [Nat.xor_zero]
        ac_rfl
      · have h2 : ¬ (m < m + 1 ∧ (V m).testBit j = true) := fun h => hb h.2
        rw [if_neg hb, if_neg hb, if_neg h2]
    · rw [upd_ne S _ hmc]
      have hiff : (c < m ∧ (V c).testBit j = true) ↔ (c < m + 1 ∧ (V c).testBit j = true) := by
        constructor
        · intro h; exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩
        · intro h; exact ⟨by omega, h.2⟩
      by_cases hc : c < m ∧ (V c).testBit j = true
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        ac_rfl
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        simp only [Nat.xor_zero]

/-- with unit vectors `V c = 2 ^ c` (for `c < q`), the pairing picks out entry `j` -/
theorem phiG_units (q : Nat) (S : Nat → Nat) (j : Nat) : ∀ m, m ≤ q →
    phiG (fun c => if c < q then 2 ^ c else 0) S j m = if j < m then S j else 0
  | 0, _ => by simp [phiG]
  | m + 1, hm => by
    simp only [phiG]
    rw [phiG_units q S j m (Nat.le_of_succ_le hm)]
    have hmq : m < q := hm
    simp only [hmq, ite_true, Nat.testBit_two_pow]
    by_cases hj : j < m
    · have hne : ¬ (m = j) := by omega
      have hj1 : j < m + 1 := by omega
      simp [hj, hne, hj1]
    · by_cases hjm : j = m
      · subst hjm
        simp
      · have hj1 : ¬ j < m + 1 := by omega
        have hne : ¬ (m = j) := by omega
        simp [hj, hne, hj1]

/-! ## Counting nonempty registers -/

/-- `1` for a filled register, `0` for an empty one -/
def ind : Option Nat → Nat
  | none => 0
  | some _ => 1

/-- number of `c < m` with `reg c ≠ none` -/
def cnt (reg : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cnt reg m + ind (reg m)

theorem cnt_congr {r r' : Nat → Option Nat} : ∀ {m : Nat}, (∀ c, c < m → r c = r' c) → cnt r m = cnt r' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [cnt]
    rw [cnt_congr (fun c hc => h c (Nat.lt_succ_of_lt hc)), h m (Nat.lt_succ_self m)]

theorem cnt_upd (reg : Nat → Option Nat) (c : Nat) (o : Option Nat) :
    ∀ m, c < m → cnt (upd reg c o) m + ind (reg c) = cnt reg m + ind o
  | 0, h => absurd h (Nat.not_lt_zero c)
  | m + 1, h => by
    simp only [cnt]
    by_cases hmc : m = c
    · subst hmc
      rw [upd_same]
      have hge : ∀ c', c' < m → upd reg m o c' = reg c' := fun c' hc' => upd_ne reg o (by omega)
      have : cnt (upd reg m o) m = cnt reg m := cnt_congr hge
      omega
    · rw [upd_ne reg o hmc]
      have := cnt_upd reg c o m (by omega)
      omega

theorem cnt_full (reg : Nat → Option Nat) : ∀ m, (∀ c, c < m → reg c ≠ none) → cnt reg m = m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [cnt]
    rw [cnt_full reg m (fun c hc => h c (Nat.lt_succ_of_lt hc))]
    have := h m (Nat.lt_succ_self m)
    cases hr : reg m with
    | none => exact absurd hr this
    | some _ => rfl

theorem cnt_none : ∀ m, cnt (fun _ => none) m = 0
  | 0 => rfl
  | m + 1 => by simp only [cnt, cnt_none m]; rfl

end AddLB
