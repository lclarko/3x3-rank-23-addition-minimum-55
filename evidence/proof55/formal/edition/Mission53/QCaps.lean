module
public import Mission53.QBind
/-!
All-length occurrence inequalities on earlier classes imply the literal
capacity checks. One zero cut also rules out fewer than 17 occurrences,
so this proof need not pad a short decomposition.
-/
@[expose] public section
namespace Mission53.RR.Q321
open AddLB Reduction

theorem inside_cut {X T : List Nat} (h : Mission53.RR.Union.contains (fibers X) T = true)
    {x : Nat} (lo : x < 512) (inside : red x = 0 ∨ red x ∈ X) : x ∈ T := by
  open Mission53.RR.Union in
    have yes : x ∈ fibers X := by
      apply List.mem_flatMap.mpr
      refine ⟨red x,List.mem_cons.mpr inside,?_⟩
      exact List.mem_map.mpr ⟨x ^^^ red x,(canonical ⟨x,lo⟩).2.2,by
        simp [Nat.xor_assoc]⟩
    have e : mask (fibers X) &&& mask T = mask (fibers X) := by
      simpa only [contains, beq_iff_eq] using h
    have b := congrArg (fun t => t.testBit x) e
    rw [Nat.testBit_and,(mask_bit (fibers X) x).mpr yes] at b
    exact (mask_bit T x).mp (by simpa using b)

private theorem paid {X T : List Nat} (h : Mission53.RR.Union.contains (fibers X) T = true)
    (W : List Nat) (lo : ∀ x ∈ W, x < 512) :
    (W.filter (fun x => decide (x ∉ T))).length +
    ((proj W).filter (fun x => decide (x ∈ X))).length ≤ (proj W).length := by
  induction W with
  | nil => exact Nat.le_refl _
  | cons x W ih =>
    have step := ih (fun y hy => lo _ (List.mem_cons_of_mem _ hy))
    have small := lo x List.mem_cons_self
    have tape : proj (x :: W) = if red x != 0 then red x :: proj W else proj W := by
      simp [proj,List.filter_cons]
    rw [tape]
    by_cases hz : red x = 0
    · have itm := inside_cut h small (Or.inl hz)
      simpa [List.filter_cons,itm,hz] using step
    by_cases hm : red x ∈ X
    · have itm := inside_cut h small (Or.inr hm)
      simp [itm,hz,hm] at step ⊢;omega
    by_cases hit : x ∈ T <;> simp [hit,hz,hm] at step ⊢ <;> omega

def Earlier : Prop := ∀ j, j < 321 → Claim j

theorem charge (prev : Earlier) {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (z : List Nat × Nat) (hz : z ∈ cuts) :
    17 + ((raw u).filter (fun x => decide (x ∈ z.1))).length ≤ (raw u).length + z.2 := by
  rw [← envelope.2] at hz
  obtain ⟨⟨e,t⟩,hm,rfl⟩ := List.mem_map.mp hz
  have ok := List.all_eq_true.mp correct _ hm
  change (e.check 321 && ((row e.source).lower + t.2 == 17) &&
    Mission53.RR.Union.contains (fibers t.1) (moved e)) = true at ok
  simp only [Move.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨h,hl,hr⟩,eq⟩,incl⟩ := ok
  have lower := transport e (by omega) hl hr (prev _ h) n u v w hd
  have bound := paid incl _ (below hd)
  rw [projected_count] at bound
  change 17 + ((proj (words u)).filter (fun x => decide (x ∈ t.1))).length ≤
      (proj (words u)).length + t.2
  omega

theorem forced (prev : Earlier) {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (few : outsideCount (space 321) u < 18) : Meets (raw u) := by
  have up : (raw u).length < 18 := by rw [raw_length hd]; exact few
  have bot := charge prev hd ([4],0) (by decide +kernel)
  change 17 + _ ≤ (raw u).length + 0 at bot
  refine ⟨by omega,raw_valid hd,?_⟩
  intro z hz
  have := charge prev hd z hz
  omega

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.forced
