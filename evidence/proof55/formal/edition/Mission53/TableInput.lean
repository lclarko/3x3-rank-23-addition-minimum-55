module
public import Mission53.Original

/-! Direct finite bit-matrix table semantics. The literal condition equations
and scalar program outputs match the retained FullTable_02_Defs definitions;
no tensor identity or all-length bound is part of the numerical premise. -/
@[expose] public section
namespace Mission53.RR
open AddLB

/-- In-order XOR sum of a finite list. -/
def tableParity {α : Type} (L : List α) (f : α → Bool) : Bool :=
  L.foldr (fun a acc => f a ^^ acc) false

/-- Ordinary coordinate (i,k) of the product of two row-major bit masks. -/
def tableProduct (x y i k : Nat) : Bool :=
  xsum (fun j => x.testBit (3*i+j) && y.testBit (3*j+k)) 3

/-- Scalar output of the in-order list of rank-one products. The stored third
leg uses the trace convention, so bit 3*k+i is the direct output coefficient. -/
def tableOutput {n : Nat} (u v w : Fin n → Nat) (x y i k : Nat) : Bool :=
  tableParity (List.finRange n) (fun t => dot x (u t) && dot y (v t) && (w t).testBit (3*k+i))

/-- No short finite bit program works on all inputs meeting the literal basis.
No decomposition identity is assumed here. -/
def TableAtLeast (S : List Nat) (r : Nat) : Prop :=
  ∀ n, n < r → ∀ u v w : Fin n → Nat,
    (∀ t, u t < 512 ∧ v t < 512 ∧ w t < 512) →
    ¬ (∀ x, x < 512 → ∀ y, y < 512 → (∀ a ∈ S, dot x a = false) →
      ∀ i, i < 3 → ∀ k, k < 3 → tableOutput u v w x y i k = tableProduct x y i k)

def TableInput : Prop := ∀ b ∈ rows, TableAtLeast b.basis b.lower

private theorem slice_general {n : Nat} {u v w : Fin n → Nat}
    (hd : IsDecomp u v w) (q : Nat) (b c : Nat) (hb : b < 9) (hc : c < 9) :
    xsum (fun t => dot q (ofFin u t) && (ofFin v t).testBit b && (ofFin w t).testBit c) n =
      slice q b c := by
  simp only [dot, right_parity, slice]
  rw [parity_swap n 9]
  apply xsum_congr
  intro a ha
  rw [← hd.2 a b c ha hb hc, left_parity]
  simp only [Bool.and_assoc]

private def tableMul (q x : Nat) := rowChange (fun i j => q.testBit (3*i+j)) x
private theorem tableMul_bit (q x : Nat) {k : Nat} (h : k < 9) :
    (tableMul q x).testBit k = xsum (fun j =>
      q.testBit (3*(k/3)+j) && x.testBit (3*j+k%3)) 3 := by
  unfold tableMul rowChange
  rw [bit_pack h]

private theorem scalar_general {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) (q x : Nat)
    {k : Nat} (hk : k < 9) :
    (tableMul q x).testBit k = xsum (fun t =>
      dot q (ofFin u t) && dot x (ofFin v t) &&
        (ofFin w t).testBit (3*(k%3)+k/3)) n := by
  have hv (b : Nat) (hb : b < 9) :
      slice q b (3*(k%3)+k/3) =
        if b%3=k%3 then q.testBit (3*(k/3)+b/3) else false := by
    unfold slice
    have step (a : Nat) (ha : a < 9) :
        (q.testBit a && tT a b (3*(k%3)+k/3)) =
        if a = 3*(k/3)+b/3 then (if b%3=k%3 then q.testBit a else false) else false := by
      have o := coord_cyclic ha (show k/3<3 by omega) (show b/3<3 by omega)
        (show k%3<3 by omega) (show b%3<3 by omega)
      rw [Nat.div_add_mod] at o
      rw [o]
      by_cases e : a = 3*(k/3)+b/3 <;> by_cases h : b%3=k%3 <;> simp [e,h]
    rw [xsum_congr step]
    exact parity_at (i:=3*(k/3)+b/3) (by omega) (fun a => if b%3=k%3 then q.testBit a else false)
  have expand (t : Nat) (_ : t < n) :
      (dot q (ofFin u t) && dot x (ofFin v t) && (ofFin w t).testBit (3*(k%3)+k/3)) =
      xsum (fun b => x.testBit b && (dot q (ofFin u t) &&
        (ofFin v t).testBit b && (ofFin w t).testBit (3*(k%3)+k/3))) 9 := by
    unfold dot
    simp only [left_parity,right_parity]
    apply xsum_congr
    intro b _
    simp only [Bool.and_assoc,Bool.and_left_comm]
  rw [xsum_congr expand, parity_swap n 9]
  have seq (b : Nat) (hb : b < 9) :
      xsum (fun t => x.testBit b && (dot q (ofFin u t) && (ofFin v t).testBit b &&
          (ofFin w t).testBit (3*(k%3)+k/3))) n =
        (x.testBit b && (if b%3 = k%3 then q.testBit (3*(k/3)+b/3) else false)) := by
    rw [← left_parity,slice_general hd q _ _ hb (by omega),hv b hb]
  rw [xsum_congr seq, parity_nine, tableMul_bit _ _ hk]
  apply xsum_congr
  intro j hj
  symm
  have sub (t : Nat) (ht : t < 3) :
      (x.testBit (3*j+t) && (if (3*j+t)%3=k%3 then
        q.testBit (3*(k/3)+(3*j+t)/3) else false)) =
      if t=k%3 then q.testBit (3*(k/3)+j) && x.testBit (3*j+t) else false := by
    rw [show (3*j+t)%3=t by omega,show (3*j+t)/3=j by omega]
    by_cases e : t=k%3 <;> simp [e,Bool.and_comm]
  rw [xsum_congr sub]
  exact parity_at (i:=k%3) (by omega) (fun t => q.testBit (3*(k/3)+j) && x.testBit (3*j+t))


private theorem parity_append {α : Type} (L M : List α) (f : α → Bool) :
    tableParity (L ++ M) f = (tableParity L f ^^ tableParity M f) := by
  induction L with
  | nil => simp [tableParity]
  | cons a L ih =>
    change (f a ^^ tableParity (L ++ M) f) = ((f a ^^ tableParity L f) ^^ tableParity M f)
    rw [ih, Bool.xor_assoc]

private theorem parity_map {α β : Type} (L : List α) (g : α → β) (f : β → Bool) :
    tableParity (L.map g) f = tableParity L (fun a => f (g a)) := by
  simp [tableParity, List.foldr_map]

private theorem parity_fin {n : Nat} (f : Fin n → Bool) :
    tableParity (List.finRange n) f =
      xsum (fun i => if h : i < n then f ⟨i,h⟩ else false) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, parity_append, parity_map, ih]
    simp only [tableParity, List.foldr_cons, List.foldr_nil, Bool.xor_false, xsum]
    congr 1
    · apply xsum_congr
      intro i hi
      simp [hi, show i < n+1 by omega]
    · simp only [Nat.lt_succ_self, dite_true]
      exact congrArg f (Fin.ext (by simp))

private theorem parity_get {α : Type} (J : List α) (f : α → Bool) :
    tableParity (List.finRange J.length) (fun i => f J[i.val]) = tableParity J f := by
  have he : (List.finRange J.length).map (fun i => J[i.val]) = J := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  calc
    _ = tableParity ((List.finRange J.length).map (fun i => J[i.val])) f :=
      (parity_map _ _ _).symm
    _ = _ := congrArg (fun L => tableParity L f) he

private theorem parity_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Bool)
    (hz : ∀ a ∈ L, p a = false → f a = false) :
    tableParity (L.filter p) f = tableParity L f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ht : ∀ b ∈ L, p b = false → f b = false :=
      fun b hb he => hz b (List.mem_cons_of_mem a hb) he
    cases he : p a with
    | false =>
      have hf := hz a List.mem_cons_self he
      simpa only [List.filter_cons, he, Bool.false_eq_true, ite_false,
        tableParity, List.foldr_cons, hf, Bool.false_xor] using ih ht
    | true =>
      change tableParity ((a :: L).filter p) f = (f a ^^ tableParity L f)
      rw [List.filter_cons_of_pos he]
      change (f a ^^ tableParity (L.filter p) f) = _
      rw [ih ht]

/-- Every actual tensor identity evaluates to ordinary matrix multiplication,
    at every length, in the literal scalar-output convention of TableAtLeast. -/
theorem table_of_identity {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (x y i k : Nat) (hi : i < 3) (hk : k < 3) :
    tableOutput u v w x y i k = tableProduct x y i k := by
  rw [tableOutput, parity_fin]
  have he : ∀ t, t < n →
      (if ht : t < n then dot x (u ⟨t,ht⟩) && dot y (v ⟨t,ht⟩) &&
        (w ⟨t,ht⟩).testBit (3*k+i) else false) =
      (dot x (ofFin u t) && dot y (ofFin v t) && (ofFin w t).testBit (3*k+i)) := by
    intro t ht
    simp only [ht, dite_true, ofFin_lt _ ht]
  rw [xsum_congr he]
  have hs := scalar_general hd x y (k:=3*i+k) (by omega)
  rw [tableMul_bit _ _ (show 3*i+k<9 by omega)] at hs
  have d : (3*i+k)/3 = i := by omega
  have m : (3*i+k)%3 = k := by omega
  simpa only [d,m,tableProduct] using hs.symm

/-- Every consequence of the literal condition list vanishes on allowed inputs. -/
theorem table_ann_span (S : List Nat) (x : Nat)
    (h : ∀ a ∈ S, dot x a = false) : ∀ a ∈ spanWords S, dot x a = false := by
  have hc (m : Nat) : ∀ k, k ≤ S.length →
      dot x (combine (fun j => S.getD j 0) m k) = false := by
    intro k
    induction k with
    | zero => intro _; exact dot_zero_right x
    | succ k ih =>
      intro hk
      rw [combine, dot_xor_right, ih (by omega)]
      have hg : dot x (S.getD k 0) = false := by
        apply h
        have ht : k < S.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        exact List.getElem_mem ht
      cases m.testBit k with
      | false => simp [dot_zero_right]
      | true => simpa only [Bool.false_xor, ↓reduceIte] using hg
  intro a ha
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
  exact hc m S.length (Nat.le_refl _)


/-- A restricted finite table bound implies the corresponding all-length
outside-span count: remove exactly the silent slots, preserving their order. -/
theorem restricted (S : List Nat) (r : Nat) (table : TableAtLeast S r) :
    Fact (spanWords S) r := by
  classical
  intro n u v w hd
  let J := (List.finRange n).filter (fun t => decide (u t ∉ spanWords S))
  change r ≤ J.length
  by_cases enough : r ≤ J.length
  · exact enough
  have short : J.length < r := by omega
  have masks : ∀ t : Fin J.length,
      u J[t.val] < 512 ∧ v J[t.val] < 512 ∧ w J[t.val] < 512 :=
    fun t => hd.1 J[t.val]
  apply False.elim
  apply table J.length short (fun t => u J[t.val]) (fun t => v J[t.val])
    (fun t => w J[t.val]) masks
  intro x hx y hy ann i hi k hk
  let f : Fin n → Bool := fun t => dot x (u t) && dot y (v t) && (w t).testBit (3*k+i)
  have silent : ∀ t ∈ List.finRange n,
      decide (u t ∉ spanWords S) = false → f t = false := by
    intro t _ he
    have hm : u t ∈ spanWords S := by simpa using he
    have hz := table_ann_span S x ann (u t) hm
    simp only [f, hz, Bool.false_and]
  change tableParity (List.finRange J.length) (fun t => f J[t.val]) = _
  rw [parity_get]
  change tableParity ((List.finRange n).filter (fun t => decide (u t ∉ spanWords S))) f = _
  rw [parity_filter _ _ _ silent]
  exact table_of_identity hd x y i k hi hk

/-- The literal finite numerical table suffices for the all-length RR input. -/
theorem inputs_of_table (table : TableInput) : Inputs := by
  intro b hb
  exact restricted b.basis b.lower (table b hb)

end Mission53.RR

#print axioms Mission53.RR.table_of_identity
#print axioms Mission53.RR.table_ann_span
#print axioms Mission53.RR.restricted
#print axioms Mission53.RR.inputs_of_table
