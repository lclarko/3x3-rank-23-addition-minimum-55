module
public import Mission53.Xor
/-! Binary changes of row frame and transpose preserve tensor realizability.
No gate-count or slot-permutation claim is made here. -/
@[expose] public section
namespace Mission53
open AddLB

abbrev Mat := Nat → Nat → Bool

def PairInv (P R : Mat) : Prop :=
  ∀ i, i < 3 → ∀ j, j < 3 →
    xsum (fun a => P i a && R a j) 3 = decide (i = j)

def rowChange (P : Mat) (x : Nat) : Nat :=
  bsum (fun q => xsum (fun a => P (q / 3) a && x.testBit (3*a + q % 3)) 3) 9

/-- Right multiplication of the trace third leg by the inverse frame. -/
def colChange (R : Mat) (x : Nat) : Nat :=
  bsum (fun q => xsum (fun c => R c (q % 3) && x.testBit (3*(q / 3) + c)) 3) 9

def reflect (x : Nat) : Nat :=
  bsum (fun q => x.testBit (3*(q % 3) + q / 3)) 9

def Realizable {n : Nat} (u : Fin n → Nat) : Prop :=
  ∃ v w : Fin n → Nat, IsDecomp u v w

/-- A leg belongs to a decomposition whose three factors are nonzero in every term. -/
def ActiveLeg {n : Nat} (u : Fin n → Nat) : Prop :=
  ∃ v w : Fin n → Nat, IsDecomp u v w ∧
    ∀ i, u i ≠ 0 ∧ v i ≠ 0 ∧ w i ≠ 0

inductive Reframe {n : Nat} : (Fin n → Nat) → (Fin n → Nat) → Prop
  | refl (u) : Reframe u u
  | step (u) (P R : Mat) (hPR : PairInv P R) (hRP : PairInv R P) :
      Reframe u (fun t => rowChange P (u t))
  | transpose (u) : Reframe u (fun t => reflect (u t))
  | trans {u v w} : Reframe u v → Reframe v w → Reframe u w

/-- Expand two independent linear combinations through a tensor contraction. -/
theorem tensor_expand (n m k : Nat) (p r : Nat → Bool)
    (f h : Nat → Nat → Bool) (g : Nat → Bool) :
    xsum (fun t => xsum (fun a => p a && f t a) m && g t &&
      xsum (fun c => r c && h t c) k) n =
    xsum (fun a => xsum (fun c => p a && r c &&
      xsum (fun t => f t a && g t && h t c) n) k) m := by
  have pointwise (t : Nat) :
      (xsum (fun a => p a && f t a) m && g t &&
        xsum (fun c => r c && h t c) k) =
      xsum (fun a => xsum (fun c => p a && r c &&
        (f t a && g t && h t c)) k) m := by
    rw [right_parity, right_parity]
    apply xsum_congr
    intro a _
    rw [left_parity]
    apply xsum_congr
    intro c _
    cases p a <;> cases r c <;> cases f t a <;> cases g t <;> cases h t c <;> rfl
  rw [xsum_congr (fun t _ => pointwise t), parity_swap n m]
  apply xsum_congr
  intro a _
  rw [parity_swap n k]
  apply xsum_congr
  intro c _
  exact (left_parity (p a && r c) (fun t => f t a && g t && h t c) n).symm

/-- The six coordinate indices of the matrix multiplication tensor. -/
theorem tensor_coordinates (i j b k l a : Nat)
    (hi : i < 3) (hj : j < 3) (hb : b < 3)
    (hk : k < 3) (hl : l < 3) (ha : a < 3) :
    tT (3*i+j) (3*b+k) (3*l+a) =
      (decide (j = b) && decide (k = l) && decide (a = i)) := by
  have h1 : 3*i+j < 9 := by omega
  have h2 : 3*b+k < 9 := by omega
  have h3 : 3*l+a < 9 := by omega
  have d1 : (3*i+j) / 3 = i := by omega
  have d2 : (3*b+k) / 3 = b := by omega
  have d3 : (3*l+a) / 3 = l := by omega
  have m1 : (3*i+j) % 3 = j := by omega
  have m2 : (3*b+k) % 3 = k := by omega
  have m3 : (3*l+a) % 3 = a := by omega
  simp [tT, h1, h2, h3, d1, d2, d3, m1, m2, m3, Bool.beq_eq_decide_eq]

/-- Transposing all three legs and swapping the last two preserves the tensor. -/
theorem tensor_reflect : ∀ a b c : Fin 9,
    tT (3*(a.val%3)+a.val/3) (3*(c.val%3)+c.val/3) (3*(b.val%3)+b.val/3) =
      tT a.val b.val c.val := by decide

/-- Contracting the row frame and its right inverse leaves the tensor unchanged. -/
theorem tensor_frame (P R : Mat) (hPR : PairInv P R)
    (i j b k l c : Nat) (hi : i < 3) (hj : j < 3) (hb : b < 3)
    (hk : k < 3) (hl : l < 3) (hc : c < 3) :
    xsum (fun a => xsum (fun d => P i a && R d c &&
      tT (3*a+j) (3*b+k) (3*l+d)) 3) 3 =
      tT (3*i+j) (3*b+k) (3*l+c) := by
  have inner (a : Nat) (ha : a < 3) :
      xsum (fun d => P i a && R d c && tT (3*a+j) (3*b+k) (3*l+d)) 3 =
        (P i a && R a c && (decide (j = b) && decide (k = l))) := by
    calc
      _ = xsum (fun d => if d = a then
          P i a && R d c && (decide (j = b) && decide (k = l)) else false) 3 := by
        apply xsum_congr
        intro d hd
        rw [tensor_coordinates a j b k l d ha hj hb hk hl hd]
        by_cases he : d = a <;> simp [he, Bool.and_assoc]
      _ = _ := parity_at ha _
  rw [xsum_congr inner, ← right_parity, hPR i hi c hc,
    tensor_coordinates i j b k l c hi hj hb hk hl hc]
  by_cases he : i = c
  · subst c
    simp
  · have he' : c ≠ i := Ne.symm he
    simp [he, he']

/-- Left multiplication of U by P is paired with right multiplication of W by R. -/
theorem decomp_rowChange {n : Nat} {u v w : Fin n → Nat}
    (hd : IsDecomp u v w) (P R : Mat) (hPR : PairInv P R) :
    IsDecomp (fun t => rowChange P (u t)) v (fun t => colChange R (w t)) := by
  refine ⟨fun t => ⟨bsum_lt _ 9, (hd.1 t).2.1, bsum_lt _ 9⟩, ?_⟩
  intro α β γ hα hβ hγ
  have ua (t : Nat) (ht : t < n) :
      (ofFin (fun t => rowChange P (u t)) t).testBit α =
        xsum (fun a => P (α/3) a && (ofFin u t).testBit (3*a+α%3)) 3 := by
    rw [ofFin_lt _ ht, ofFin_lt _ ht]
    exact bit_pack hα _
  have wc (t : Nat) (ht : t < n) :
      (ofFin (fun t => colChange R (w t)) t).testBit γ =
        xsum (fun c => R c (γ%3) && (ofFin w t).testBit (3*(γ/3)+c)) 3 := by
    rw [ofFin_lt _ ht, ofFin_lt _ ht]
    exact bit_pack hγ _
  calc
    _ = xsum (fun t =>
        xsum (fun a => P (α/3) a && (ofFin u t).testBit (3*a+α%3)) 3 &&
        (ofFin v t).testBit β &&
        xsum (fun c => R c (γ%3) && (ofFin w t).testBit (3*(γ/3)+c)) 3) n := by
      apply xsum_congr
      intro t ht
      rw [ua t ht, wc t ht]
    _ = xsum (fun a => xsum (fun c => P (α/3) a && R c (γ%3) &&
        xsum (fun t => (ofFin u t).testBit (3*a+α%3) &&
          (ofFin v t).testBit β && (ofFin w t).testBit (3*(γ/3)+c)) n) 3) 3 :=
      tensor_expand n 3 3 _ _ _ _ _
    _ = xsum (fun a => xsum (fun c => P (α/3) a && R c (γ%3) &&
        tT (3*a+α%3) β (3*(γ/3)+c)) 3) 3 := by
      apply xsum_congr
      intro a ha
      apply xsum_congr
      intro c hc
      rw [hd.2 (3*a+α%3) β (3*(γ/3)+c) (by omega) hβ (by omega)]
    _ = tT α β γ := by
      have h := tensor_frame P R hPR (α/3) (α%3) (β/3) (β%3) (γ/3) (γ%3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have eα : 3*(α/3)+α%3 = α := by omega
      have eβ : 3*(β/3)+β%3 = β := by omega
      have eγ : 3*(γ/3)+γ%3 = γ := by omega
      simpa only [eα, eβ, eγ] using h

/-- The first-leg transpose is realized by transposing and swapping the other legs. -/
theorem decomp_reflect {n : Nat} {u v w : Fin n → Nat}
    (hd : IsDecomp u v w) :
    IsDecomp (fun t => reflect (u t)) (fun t => reflect (w t)) (fun t => reflect (v t)) := by
  refine ⟨fun _ => ⟨bsum_lt _ 9, bsum_lt _ 9, bsum_lt _ 9⟩, ?_⟩
  intro α β γ hα hβ hγ
  calc
    _ = xsum (fun t => (ofFin u t).testBit (3*(α%3)+α/3) &&
        (ofFin v t).testBit (3*(γ%3)+γ/3) &&
        (ofFin w t).testBit (3*(β%3)+β/3)) n := by
      apply xsum_congr
      intro t ht
      rw [ofFin_lt _ ht, ofFin_lt _ ht, ofFin_lt _ ht,
        ofFin_lt u ht, ofFin_lt v ht, ofFin_lt w ht]
      simp only [reflect, bit_pack hα, bit_pack hβ, bit_pack hγ]
      cases (u ⟨t, ht⟩).testBit (3*(α%3)+α/3) <;>
        cases (v ⟨t, ht⟩).testBit (3*(γ%3)+γ/3) <;>
        cases (w ⟨t, ht⟩).testBit (3*(β%3)+β/3) <;> rfl
    _ = tT (3*(α%3)+α/3) (3*(γ%3)+γ/3) (3*(β%3)+β/3) :=
      hd.2 _ _ _ (by omega) (by omega) (by omega)
    _ = tT α β γ := tensor_reflect ⟨α, hα⟩ ⟨β, hβ⟩ ⟨γ, hγ⟩

/-- Every finite frame chain preserves existence of a matrix multiplication decomposition. -/
theorem Reframe.realizable {n : Nat} {u u' : Fin n → Nat}
    (h : Reframe u u') (h0 : Realizable u) : Realizable u' := by
  induction h with
  | refl _ => exact h0
  | step _ P R hPR _ =>
    obtain ⟨v, w, hd⟩ := h0
    exact ⟨v, (fun t => colChange R (w t)), decomp_rowChange hd P R hPR⟩
  | transpose _ =>
    obtain ⟨v, w, hd⟩ := h0
    exact ⟨(fun t => reflect (w t)), (fun t => reflect (v t)), decomp_reflect hd⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h0)

/-- Composing two binary linear maps collects their matrix product. -/
theorem linear_expand (m k : Nat) (p : Nat → Bool) (r : Nat → Nat → Bool)
    (f : Nat → Bool) :
    xsum (fun a => p a && xsum (fun b => r a b && f b) k) m =
      xsum (fun b => xsum (fun a => p a && r a b) m && f b) k := by
  calc
    _ = xsum (fun a => xsum (fun b => p a && r a b && f b) k) m := by
      apply xsum_congr
      intro a _
      rw [left_parity]
      apply xsum_congr
      intro b _
      exact (Bool.and_assoc _ _ _).symm
    _ = xsum (fun b => xsum (fun a => p a && r a b && f b) m) k := parity_swap m k _
    _ = _ := by
      apply xsum_congr
      intro b _
      exact (right_parity (fun a => p a && r a b) m (f b)).symm

theorem parity_delta (n i : Nat) (hi : i < n) (f : Nat → Bool) :
    xsum (fun j => decide (j = i) && f j) n = f i := by
  calc
    _ = xsum (fun j => if j = i then f j else false) n := by
      apply xsum_congr
      intro j _
      by_cases he : j = i <;> simp [he]
    _ = _ := parity_at hi f

theorem parity_delta_symm (n i : Nat) (hi : i < n) (f : Nat → Bool) :
    xsum (fun j => decide (i = j) && f j) n = f i := by
  calc
    _ = xsum (fun j => decide (j = i) && f j) n := by
      apply xsum_congr
      intro j _
      by_cases he : i = j
      · subst j; rfl
      · have he' : j ≠ i := Ne.symm he
        simp [he, he']
    _ = _ := parity_delta n i hi f

/-- The row maps cancel on the actual nine-bit mask space. -/
theorem rowChange_cancel (P R : Mat) (hPR : PairInv P R)
    {x : Nat} (hx : x < 512) : rowChange P (rowChange R x) = x := by
  apply bit_bound_ext (bsum_lt _ 9) hx
  intro q hq
  change (bsum (fun z => xsum (fun a => P (z/3) a &&
    (rowChange R x).testBit (3*a+z%3)) 3) 9).testBit q = x.testBit q
  rw [bit_pack hq]
  calc
    _ = xsum (fun a => P (q/3) a &&
        xsum (fun b => R a b && x.testBit (3*b+q%3)) 3) 3 := by
      apply xsum_congr
      intro a ha
      have hab : 3*a+q%3 < 9 := by omega
      have hd : (3*a+q%3)/3 = a := by omega
      have hm : (3*a+q%3)%3 = q%3 := by omega
      rw [rowChange, bit_pack hab, hd, hm]
    _ = xsum (fun b => xsum (fun a => P (q/3) a && R a b) 3 &&
        x.testBit (3*b+q%3)) 3 := linear_expand 3 3 _ _ _
    _ = xsum (fun b => decide (q/3 = b) && x.testBit (3*b+q%3)) 3 := by
      apply xsum_congr
      intro b hb
      rw [hPR (q/3) (by omega) b hb]
    _ = x.testBit (3*(q/3)+q%3) := parity_delta_symm 3 (q/3) (by omega) _
    _ = x.testBit q := by congr 1; omega

/-- Right-multiplication maps cancel in the opposite composition order. -/
theorem colChange_cancel (P R : Mat) (hPR : PairInv P R)
    {x : Nat} (hx : x < 512) : colChange R (colChange P x) = x := by
  apply bit_bound_ext (bsum_lt _ 9) hx
  intro q hq
  change (bsum (fun z => xsum (fun a => R a (z%3) &&
    (colChange P x).testBit (3*(z/3)+a)) 3) 9).testBit q = x.testBit q
  rw [bit_pack hq]
  calc
    _ = xsum (fun a => R a (q%3) &&
        xsum (fun b => P b a && x.testBit (3*(q/3)+b)) 3) 3 := by
      apply xsum_congr
      intro a ha
      have hab : 3*(q/3)+a < 9 := by omega
      have hd : (3*(q/3)+a)/3 = q/3 := by omega
      have hm : (3*(q/3)+a)%3 = a := by omega
      rw [colChange, bit_pack hab, hd, hm]
    _ = xsum (fun b => xsum (fun a => R a (q%3) && P b a) 3 &&
        x.testBit (3*(q/3)+b)) 3 := linear_expand 3 3 _ _ _
    _ = xsum (fun b => decide (b = q%3) && x.testBit (3*(q/3)+b)) 3 := by
      apply xsum_congr
      intro b hb
      have hc : xsum (fun a => R a (q%3) && P b a) 3 = decide (b = q%3) := by
        rw [xsum_congr (fun a _ => Bool.and_comm _ _)]
        exact hPR b hb (q%3) (by omega)
      rw [hc]
    _ = x.testBit (3*(q/3)+q%3) := parity_delta 3 (q%3) (by omega) _
    _ = x.testBit q := by congr 1; omega

/-- Transpose is an involution on nine-bit masks. -/
theorem reflect_cancel {x : Nat} (hx : x < 512) : reflect (reflect x) = x := by
  apply bit_bound_ext (bsum_lt _ 9) hx
  intro q hq
  have ht : 3*(q%3)+q/3 < 9 := by omega
  have he : 3*((3*(q%3)+q/3)%3)+(3*(q%3)+q/3)/3 = q := by omega
  change (bsum (fun z => (reflect x).testBit (3*(z%3)+z/3)) 9).testBit q = x.testBit q
  rw [bit_pack hq]
  change (bsum (fun z => x.testBit (3*(z%3)+z/3)) 9).testBit
    (3*(q%3)+q/3) = x.testBit q
  rw [bit_pack ht, he]

theorem rowChange_zero (P : Mat) : rowChange P 0 = 0 := by
  simp only [rowChange, Nat.zero_testBit, Bool.and_false, parity_false]
  decide

theorem colChange_zero (P : Mat) : colChange P 0 = 0 := by
  simp only [colChange, Nat.zero_testBit, Bool.and_false, parity_false]
  decide

theorem reflect_zero : reflect 0 = 0 := by decide

theorem rowChange_nonzero (P R : Mat) (hRP : PairInv R P)
    {x : Nat} (hx : x < 512) (hne : x ≠ 0) : rowChange P x ≠ 0 := by
  intro hz
  have hc := rowChange_cancel R P hRP hx
  rw [hz, rowChange_zero] at hc
  exact hne hc.symm

theorem colChange_nonzero (P R : Mat) (hRP : PairInv R P)
    {x : Nat} (hx : x < 512) (hne : x ≠ 0) : colChange R x ≠ 0 := by
  intro hz
  have hc := colChange_cancel R P hRP hx
  rw [hz, colChange_zero] at hc
  exact hne hc.symm

theorem reflect_nonzero {x : Nat} (hx : x < 512) (hne : x ≠ 0) : reflect x ≠ 0 := by
  intro hz
  have hc := reflect_cancel hx
  rw [hz, reflect_zero] at hc
  exact hne hc.symm

/-- Genuine two-way frame changes preserve activity as well as decomposition validity. -/
theorem Reframe.active {n : Nat} {u u' : Fin n → Nat}
    (h : Reframe u u') (h0 : ActiveLeg u) : ActiveLeg u' := by
  induction h with
  | refl _ => exact h0
  | step _ P R hPR hRP =>
    obtain ⟨v, w, hd, hn⟩ := h0
    refine ⟨v, (fun t => colChange R (w t)), decomp_rowChange hd P R hPR, ?_⟩
    intro t
    exact ⟨rowChange_nonzero P R hRP (hd.1 t).1 (hn t).1, (hn t).2.1,
      colChange_nonzero P R hRP (hd.1 t).2.2 (hn t).2.2⟩
  | transpose _ =>
    obtain ⟨v, w, hd, hn⟩ := h0
    refine ⟨(fun t => reflect (w t)), (fun t => reflect (v t)), decomp_reflect hd, ?_⟩
    intro t
    exact ⟨reflect_nonzero (hd.1 t).1 (hn t).1,
      reflect_nonzero (hd.1 t).2.2 (hn t).2.2, reflect_nonzero (hd.1 t).2.1 (hn t).2.1⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h0)

#print axioms Reframe.realizable
#print axioms Reframe.active
end Mission53
