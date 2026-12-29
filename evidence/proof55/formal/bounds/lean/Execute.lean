import Emitter
/- Verify execution of the copied list emitter, including indices, source
   lengths, and the update of the last-written cell. -/
namespace Cited
abbrev Bit := Bit3x3Matrix
abbrev Wt := Integer3x3Matrix
abbrev Code := List Step
abbrev Pos := Fin 3
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
variable (A B : Bit)
def val (P : Code) (j : Nat) := (run P A B)[j]?.getD false

theorem ran (P : Code) : (run P A B).length = P.length := by
  have aux (L : Code) (v : List Bool) :
      (L.foldl (fun h s => h ++ [step_value s A B h]) v).length = v.length + L.length := by
    induction L generalizing v with
    | nil => simp
    | cons a L ih => rw [List.foldl_cons,ih,List.length_append,List.length_cons];simp;omega
  simp [run,aux]

theorem ran_next (P : Code) (s : Step) :
    run (P ++ [s]) A B = run P A B ++ [step_value s A B (run P A B)] := by
  simp [run,List.foldl_append]

theorem new_val (P : Code) (s : Step) :
    val A B (P ++ [s]) P.length = step_value s A B (run P A B) := by
  rw [val,ran_next,List.getElem?_append_right]
  · simp [ran]
  · exact Nat.le_of_eq (ran A B P)

def writes (s : Step) (i j : Pos) : Bool :=
  match s with
  | .toC a b _ => a == i && b == j
  | _ => false

theorem stored_next (P : Code) (s : Step) (i j : Pos) :
    stored_value (P ++ [s]) A B i j =
      if writes s i j then step_value s A B (run P A B) else stored_value P A B i j := by
  let select (p : Step × Bool) := writes p.1 i j
  change ((((P ++ [s]).zip (run (P ++ [s]) A B)).filter select).getLast?.map Prod.snd).getD false =
      if writes s i j then _ else (((P.zip (run P A B)).filter select).getLast?.map Prod.snd).getD false
  rw [ran_next,List.zip_append (ran A B P).symm,List.filter_append]
  have eq : select (s,step_value s A B (run P A B)) = writes s i j := rfl
  cases test : writes s i j <;> simp [eq,test,List.getLast?_append]

structure Grows (P Q : Code) : Prop where
  len : P.length ≤ Q.length
  old : ∀ i, i < P.length → val A B Q i = val A B P i
  cells : ∀ i j, stored_value Q A B i j = stored_value P A B i j

variable {A B} {P Q T : Code}
theorem Grows.id (A B : Bit) (P : Code) : Grows A B P P := ⟨Nat.le_refl _,fun _ _ => rfl,fun _ _ => rfl⟩
theorem Grows.trans (g : Grows A B P Q) (k : Grows A B Q T) : Grows A B P T :=
  ⟨Nat.le_trans g.len k.len,fun i lt => (k.old i (Nat.lt_of_lt_of_le lt g.len)).trans (g.old i lt),
   fun i j => (k.cells i j).trans (g.cells i j)⟩

theorem old_snoc (A B : Bit) (P : Code) (s : Step) (j : Nat) (low : j < P.length) :
    val A B (P ++ [s]) j = val A B P j := by
  unfold val
  rw [ran_next,List.getElem?_append_left (by simpa only [ran] using low : j < (run P A B).length)]

theorem arith (A B : Bit) (P : Code) (s : Step) (skip : ∀ i j, writes s i j = false) :
    Grows A B P (P ++ [s]) := by
  refine ⟨by simp,old_snoc A B P s,fun i j => ?_⟩
  rw [stored_next,skip];rfl

def total (A B : Bit) (P : Code) (L : List (Int × Nat)) : Bool :=
  L.foldr (fun item ans => (reduceInt item.1 && val A B P item.2) ^^ ans) false

theorem total_old {L : List (Int × Nat)} (g : Grows A B P Q)
    (ok : ∀ x ∈ L, x.2 < P.length) : total A B Q L = total A B P L := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have eq := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    simp only [total,List.foldr_cons] at eq ⊢
    rw [g.old _ (ok j List.mem_cons_self),eq]

theorem accumulated (A B : Bit) (P : Code) (L : List (Int × Nat)) (x : Nat)
    (low : x < P.length) (ok : ∀ z ∈ L, z.2 < P.length) :
    let E := emit_weighted_sum P L x
    Grows A B P E.1 ∧ E.2 < E.1.length ∧
    val A B E.1 E.2 = (val A B P x ^^ total A B P L) := by
  induction L generalizing P x with
  | nil => exact ⟨.id A B P,low,(Bool.xor_false _).symm⟩
  | cons a L ih =>
    obtain ⟨w,t⟩ := a
    let U := P ++ [Step.scale w t]
    let V := U ++ [Step.add x P.length]
    have u : Grows A B P U := arith _ _ _ _ (by intros;rfl)
    have v : Grows A B U V := arith _ _ _ _ (by intros;rfl)
    have both := u.trans v
    have hU : U.length = P.length + 1 := by simp [U]
    have small : P.length + 1 < V.length := by simp [V,hU]
    have rem (z : Int × Nat) (h : z ∈ L) : z.2 < P.length := ok z (List.mem_cons_of_mem _ h)
    have eq : val A B V (P.length+1) = (val A B P x ^^ (reduceInt w && val A B P t)) := by
      rw [← hU]
      change val A B (U ++ [Step.add x P.length]) U.length = _
      rw [new_val]
      change (val A B U x ^^ val A B U P.length) = _
      rw [u.old _ low]
      exact congrArg (fun z => val A B P x ^^ z) (new_val A B P (.scale w t))
    have r := ih V (P.length+1) small (fun z h => Nat.lt_of_lt_of_le (rem z h) both.len)
    have order : V = P ++ [Step.scale w t, Step.add x P.length] := by simp [V,U]
    rw [emit_weighted_sum]
    dsimp only
    rw [← order]
    refine ⟨both.trans r.1,r.2.1,?_⟩
    rw [r.2.2,eq,total_old both rem,Bool.xor_assoc]
    rfl

end Cited
