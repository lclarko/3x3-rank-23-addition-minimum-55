module
public import Mission53.UnionBound
public import Mission53.CoverFrame
/-!
A proof-carrying reduction of the original table. Each rule uses only earlier
indices. A rule can transport one stronger bound or combine several bounds
on larger spaces by counting how often the same slot is retained.
-/
@[expose] public section
namespace Mission53.RR.Reduction

def value (e : Move) := (moved e, (row e.source).lower)
structure Rule where
  index : Nat
  uses : List Move

def valid (r : Rule) : Bool :=
  r.uses.all (fun m => m.check r.index) &&
    Union.good (space r.index) (row r.index).lower (r.uses.map value)

def Assumptions (keys : List Nat) : Prop :=
  ∀ i ∈ keys, TableAtLeast (row i).basis (row i).lower

def assigned (keys : List Nat) (rs : List Rule) :=
  (List.range 495).all (fun i => keys.contains i || rs.any (fun r => r.index == i))

theorem rule_step (r : Rule) (ok : valid r = true) (n : r.index < 495)
    (earlier : ∀ j, j < r.index → Claim j) : Claim r.index := by
  obtain ⟨all,cert⟩ := (Bool.and_eq_true _ _).mp ok
  apply Union.derive _ _ _ cert
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
  have checks := of_decide_eq_true (List.all_eq_true.mp all m hm)
  obtain ⟨h,hp,hq⟩ := checks
  exact transport m (by omega) hp hq (earlier _ h)

theorem row_proved (keys : List Nat) (rs : List Rule) (ok : rs.all valid = true)
    (covers : assigned keys rs = true) (facts : Assumptions keys)
    (i : Nat) (hi : i < 495) : Claim i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := List.all_eq_true.mp covers i (List.mem_range.mpr hi)
    rcases Bool.or_eq_true_iff.mp h with external | localProof
    · have here : i ∈ keys := List.contains_iff_mem.mp external
      exact restricted _ _ (facts i here)
    · obtain ⟨r,hr,he⟩ := List.any_eq_true.mp localProof
      have eq := beq_iff_eq.mp he
      subst i
      exact rule_step r (List.all_eq_true.mp ok r hr) hi (fun j hj => ih j hj (by omega))

set_option maxRecDepth 10000 in
theorem all_rows (keys : List Nat) (rs : List Rule) (ok : rs.all valid = true)
    (covers : assigned keys rs = true) (facts : Assumptions keys) : Inputs := by
  apply inputs_of_proper
  intro b hb hn
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem hb
  have h : row i = b := by
    simp only [row,List.getD,List.getElem?_eq_getElem hi,Option.getD,e]
  have small : i < 495 := by
    rw [size] at hi
    by_cases top : i = 495
    · subst i
      rw [← h] at hn
      exact False.elim (hn rfl)
    · omega
  rw [← h]
  exact row_proved keys rs ok covers facts i small

end Mission53.RR.Reduction
#print axioms Mission53.RR.Reduction.all_rows
