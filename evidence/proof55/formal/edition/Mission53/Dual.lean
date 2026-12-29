module
public import Mission53.Facts

/-! Exact nine-bit double-orthogonal recovery. Generator bounds matter:
low-nine-bit functionals cannot distinguish 1 from an unbounded generator 513. -/
@[expose] public section
namespace Mission53
open AddLB

theorem dot_zero_right (y : Nat) : dot y 0 = false := by
  simp [dot, parity_false]

theorem dot_comm (x y : Nat) : dot x y = dot y x := by
  simp only [dot, Bool.and_comm]

theorem dot_xor_right (y a b : Nat) : dot y (a ^^^ b) = (dot y a ^^ dot y b) := by
  unfold dot
  rw [← parity_split]
  apply xsum_congr
  intro i _
  rw [Nat.testBit_xor]
  cases y.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

theorem dot_xor_left (a b x : Nat) : dot (a ^^^ b) x = (dot a x ^^ dot b x) := by
  rw [dot_comm, dot_xor_right, dot_comm x a, dot_comm x b]

private theorem dot_unit {i : Nat} (hi : i < 9) (x : Nat) : dot (2^i) x = x.testBit i := by
  unfold dot
  have he : (fun j => (2^i).testBit j && x.testBit j) =
      (fun j => if j = i then x.testBit j else false) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  rw [he, parity_at hi]

private def linear (B : Nat → Nat) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => linear B f k ^^^ (if f k then B k else 0)

private theorem linear_congr (B : Nat → Nat) (f g : Nat → Bool) (k : Nat)
    (he : ∀ i, i < k → f i = g i) : linear B f k = linear B g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [linear]
    rw [ih (fun i hi => he i (Nat.lt_succ_of_lt hi)), he k (Nat.lt_succ_self k)]

private theorem linear_update (B : Nat → Nat) (f : Nat → Bool) (k : Nat) (b : Bool) :
    linear B (upd f k b) (k+1) = linear B f k ^^^ (if b then B k else 0) := by
  simp only [linear, upd_same]
  rw [linear_congr B (upd f k b) f k
    (fun i hi => upd_ne f b (by omega))]

private theorem combine_linear (B : Nat → Nat) (a : Nat) (f : Nat → Bool) (k : Nat)
    (he : ∀ i, i < k → a.testBit i = f i) : combine B a k = linear B f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [combine, linear]
    rw [ih (fun i hi => he i (Nat.lt_succ_of_lt hi)), he k (Nat.lt_succ_self k)]

private theorem dot_linear (B : Nat → Nat) (f : Nat → Bool) (k y : Nat)
    (h : ∀ i, i < k → dot y (B i) = false) : dot y (linear B f k) = false := by
  induction k with
  | zero => exact dot_zero_right y
  | succ k ih =>
    rw [linear, dot_xor_right, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    cases f k <;> simp [dot_zero_right, h k (Nat.lt_succ_self k)]

/-- A missing bounded vector admits a bounded functional separating it from
    every listed generator. The proof is inductive and uses exact XOR identities. -/
private theorem separate_prefix (B : Nat → Nat) (k : Nat)
    (hB : ∀ i, i < k → B i < 512) {x : Nat} (hx : x < 512)
    (hn : ∀ f, linear B f k ≠ x) :
    ∃ y, y < 512 ∧ dot y x = true ∧ ∀ i, i < k → dot y (B i) = false := by
  induction k generalizing x with
  | zero =>
    have hnz : x ≠ 0 := fun he => hn (fun _ => false) he.symm
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hnz
    have hib : i < 9 := by
      apply Decidable.byContradiction; intro hnot
      have hpow : 2^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
      simp [hz] at hi
    refine ⟨2^i, Nat.pow_lt_pow_right (by decide) hib, ?_, ?_⟩
    · rw [dot_unit hib]; exact hi
    · intro j hj; omega
  | succ k ih =>
    have hb := hB k (Nat.lt_succ_self k)
    have hb' : ∀ i, i < k → B i < 512 := fun i hi => hB i (Nat.lt_succ_of_lt hi)
    have hn1 : ∀ f, linear B f k ≠ x := by
      intro f he
      apply hn (upd f k false)
      simpa only [linear_update, Bool.false_eq_true, ite_false, Nat.xor_zero] using he
    have hn2 : ∀ f, linear B f k ≠ (x ^^^ B k) := by
      intro f he
      apply hn (upd f k true)
      rw [linear_update, he]
      simp [Nat.xor_assoc]
    obtain ⟨y,hy,hyx,hyB⟩ := ih hb' hx hn1
    obtain ⟨z,hz,hzx,hzB⟩ := ih hb' (Nat.xor_lt_two_pow (n := 9) hx hb) hn2
    have extend (a : Nat) (ha : ∀ i, i < k → dot a (B i) = false)
        (hak : dot a (B k) = false) : ∀ i, i < k+1 → dot a (B i) = false := by
      intro i hi
      by_cases hik : i < k
      · exact ha i hik
      · have he : i = k := by omega
        exact he ▸ hak
    cases hyb : dot y (B k) with
    | false => exact ⟨y,hy,hyx,extend y hyB hyb⟩
    | true =>
      rw [dot_xor_right] at hzx
      cases hzb : dot z (B k) with
      | false =>
        have hzx' : dot z x = true := by simpa [hzb] using hzx
        exact ⟨z,hz,hzx',extend z hzB hzb⟩
      | true =>
        have hzx' : dot z x = false := by
          cases he : dot z x <;> simp_all
        refine ⟨y ^^^ z, Nat.xor_lt_two_pow (n := 9) hy hz, ?_, ?_⟩
        · simp [dot_xor_left, hyx, hzx']
        · apply extend (y ^^^ z)
          · intro i hi
            simp [dot_xor_left, hyB i hi, hzB i hi]
          · simp [dot_xor_left, hyb, hzb]

theorem span_has_zero (S : List Nat) : 0 ∈ spanWords S := by
  have hz : ∀ k, combine (fun j => S.getD j 0) 0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [combine, ih]; simp
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.two_pow_pos _), hz _⟩

/-- Double-orthogonal recovery for actual bounded masks, without an external
    finite-dimensional linear-algebra theorem or certificate evaluator. -/
theorem dual_complete (S : List Nat) (hS : ∀ z ∈ S, z < 512) {x : Nat}
    (hx : x < 512)
    (h : ∀ y, y < 512 → (∀ a ∈ spanWords S, dot y a = false) → dot y x = false) :
    x ∈ spanWords S := by
  classical
  apply Decidable.byContradiction; intro hn
  let B : Nat → Nat := fun i => S.getD i 0
  have hB : ∀ i, i < S.length → B i < 512 := by
    intro i hi
    apply hS (B i)
    simp only [B, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hnot : ∀ f, linear B f S.length ≠ x := by
    intro f he
    apply hn
    apply List.mem_map.mpr
    refine ⟨bsum f S.length, List.mem_range.mpr (bsum_lt _ _), ?_⟩
    rw [combine_linear B _ f S.length (fun i hi => bit_pack hi f)]
    exact he
  obtain ⟨y,hy,hyx,hyB⟩ := separate_prefix B S.length hB hx hnot
  have hann : ∀ a ∈ spanWords S, dot y a = false := by
    intro a ha
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
    rw [combine_linear B m (fun i => m.testBit i) S.length (fun _ _ => rfl)]
    exact dot_linear B _ S.length y hyB
  have hz := h y hy hann
  simp [hz] at hyx

end Mission53

#print axioms Mission53.span_has_zero
#print axioms Mission53.dual_complete
