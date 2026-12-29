import Column
namespace Cited
set_option maxHeartbeats 800000
attribute [local irreducible] emit_weighted_sum emit_column
set_option maxRecDepth 32768
variable {A B : Bit} {P Q : Code}
abbrev Triple := Wt × Wt × Wt
def mult (A B : Bit) (m : Triple) := lin m.1 A && lin m.2.1 B
def joined (A B : Bit) (L : Decomposition) (i k : Pos) :=
  L.foldr (fun t b => (reduceInt (t.2.2 i k) && mult A B t) ^^ b) false

structure Written (A B : Bit) (P : Code) (L : Decomposition) (ks : List Nat) : Prop where
  size : zero_step < P.length
  zero : val A B P zero_step = false
  range : ∀ k ∈ ks, k < P.length
  good : ks.map (val A B P) = L.map (mult A B)
variable {L : Decomposition} {ks : List Nat}

theorem Written.forward (r : Written A B P L ks)
    (len : P.length ≤ Q.length)
    (old : ∀ k, k < P.length → val A B Q k = val A B P k) :
    Written A B Q L ks := by
  refine ⟨Nat.lt_of_lt_of_le r.size len,(old _ r.size).trans r.zero,
    fun k hk => Nat.lt_of_lt_of_le (r.range k hk) len,?_⟩
  rw [← r.good]
  exact List.map_congr_left (fun k h => old k (r.range k h))

theorem columns_ok (e : Inputs A B P) (D : Decomposition) :
    let R := emit_columns P D
    Grows A B P R.1 ∧ Written A B R.1 D R.2 := by
  induction D generalizing P with
  | nil => exact ⟨.id A B P,e.size,e.zero,fun _ h => False.elim (List.not_mem_nil h),rfl⟩
  | cons m t ih =>
    obtain ⟨u,v,w⟩ := m
    have one := product e u v
    have more := ih (e.extend one.1)
    have z := more.2
    rw [emit_columns]
    refine ⟨one.1.trans more.1,z.size,z.zero,?_,?_⟩
    · intro k h
      rcases List.mem_cons.mp h with rfl|inside
      · exact Nat.lt_of_lt_of_le one.2.1 more.1.len
      · exact z.range k inside
    · rw [List.map_cons,List.map_cons]
      exact congrArg₂ List.cons ((more.1.old _ one.2.1).trans one.2.2) z.good

theorem valid_weights (r : Written A B P L ks) (i k : Pos) (x)
    (hx : x ∈ weights_into_cell L ks i k) : Prod.snd x < P.length := by
  exact r.range _ (List.of_mem_zip hx).2

theorem matched (eq : ks.map (val A B P) = L.map (mult A B)) (i k : Pos) :
    total A B P (weights_into_cell L ks i k) = joined A B L i k := by
  induction L generalizing ks with
  | nil => cases ks <;> simp [weights_into_cell,total,joined]
  | cons x L ih =>
    cases ks with
    | nil => simp at eq
    | cons u ks =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      have h := ih eq.2
      simp only [weights_into_cell,total,joined,List.map_cons,List.zip_cons_cons,List.foldr_cons] at h ⊢
      rw [eq.1,h]


theorem cell (r : Written A B P L ks) (i j x y : Pos) :
    let U := emit_cell P L ks x y
    Written A B U L ks ∧ stored_value U A B i j =
      if (x,y) = (i,j) then joined A B L i j else stored_value P A B i j := by
  have e := accumulated A B P (weights_into_cell L ks x y) zero_step r.size (valid_weights r x y)
  rw [emit_cell]
  generalize hz : emit_weighted_sum P (weights_into_cell L ks x y) zero_step = pair at e ⊢
  obtain ⟨Q,s⟩ := pair
  dsimp only at e ⊢
  have update := r.forward e.1.len e.1.old
  refine ⟨update.forward (by simp) (old_snoc A B Q (.toC x y s)),?_⟩
  rw [stored_next,e.1.cells]
  have value : val A B Q s = joined A B L x y := by
    rw [e.2.2,r.zero,Bool.false_xor,matched r.good]
  change (if writes (.toC x y s) i j then val A B Q s else _) = _
  rw [value]
  by_cases same : (x,y) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    simp [writes]
  · have bad : writes (.toC x y s) i j ≠ true := by
      simpa [writes] using same
    rw [ite_eq_right bad,ite_eq_right same]

theorem cells (r : Written A B P L ks) (locations : List (Pos × Pos)) (i j : Pos) :
    stored_value (emit_cells P L ks locations) A B i j =
      if (i,j) ∈ locations then joined A B L i j else stored_value P A B i j := by
  induction locations generalizing P with
  | nil => simp [emit_cells]
  | cons p loc ih =>
    obtain ⟨x,y⟩ := p
    have upd := cell r i j x y
    rw [emit_cells,ih upd.1,upd.2]
    by_cases later : (i,j) ∈ loc
    · simp [later]
    · by_cases same : (x,y) = (i,j)
      · simp [later,same]
      · simp [later,same,Ne.symm same]

theorem output (L : Decomposition) (A B : Bit) (i j : Pos) :
    program_output (decomposition_to_program L) A B i j = joined A B L i j := by
  have h := columns_ok (opened A B) L
  have all : ∀ x y : Pos, (x,y) ∈ all_cells := by decide +kernel
  unfold decomposition_to_program
  generalize z : emit_columns opening_steps L = pair at h ⊢
  obtain ⟨Q,ks⟩ := pair
  change stored_value (emit_cells Q L ks all_cells) A B i j = _
  exact (cells h.2 _ _ _).trans (ite_eq_left (all _ _))

end Cited
#print axioms Cited.output
