module
public import Mission53.QData
@[expose] public section
namespace Mission53.RR.Q321

abbrev Slot := Nat × Nat
def capacity (S : List Slot) : Nat := (S.map Prod.snd).sum
def Caps (S : List Slot) (R : List Nat) : Prop :=
  ∀ z ∈ S, R.count z.1 ≤ z.2

theorem split_perm (R : List Nat) (x : Nat) :
    (List.replicate (R.count x) x ++ R.filter (fun a => !(a == x))).Perm R := by
  rw [← List.filter_beq x]
  exact List.filter_append_perm (fun a => a == x) R

theorem residual_domain {x a : Nat} {S : List Slot} {R : List Nat}
    (hd : R ⊆ ((x,a)::S).map Prod.fst) :
    R.filter (fun b => !(b == x)) ⊆ S.map Prod.fst := by
  intro b hb
  have h := List.mem_filter.mp hb
  have hm := hd h.1
  simp only [List.map_cons, List.mem_cons] at hm
  have hn : b ≠ x := by simpa using h.2
  exact hm.resolve_left hn

theorem residual_caps {x a : Nat} {S : List Slot} {R : List Nat}
    (hc : Caps ((x,a)::S) R) :
    Caps S (R.filter (fun b => !(b == x))) := by
  intro z hz
  exact Nat.le_trans (List.Sublist.count_le z.1 (List.filter_sublist))
    (hc z (List.mem_cons_of_mem _ hz))

theorem length_le_capacity {S : List Slot} {R : List Nat}
    (hd : R ⊆ S.map Prod.fst) (hc : Caps S R) : R.length ≤ capacity S := by
  induction S generalizing R with
  | nil =>
    have hr : R = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact List.not_mem_nil (hd hx)
    simp [hr,capacity]
  | cons z S ih =>
    rcases z with ⟨x,a⟩
    have ht := ih (residual_domain hd) (residual_caps hc)
    have hp := (split_perm R x).length_eq
    have hx := hc (x,a) (by simp)
    simp only [List.length_append,List.length_replicate] at hp
    simp only [capacity,List.map_cons,List.sum_cons] at *
    omega

theorem meets_perm {L K : List Nat} (hp : L.Perm K) (h : Meets L) : Meets K := by
  refine ⟨hp.length_eq.symm.trans h.1, ?_, ?_⟩
  · intro x hx
    exact h.2.1 ((hp.mem_iff).mpr hx)
  · intro z hz
    rw [← (hp.filter (fun x => decide (x ∈ z.1))).length_eq]
    exact h.2.2 z hz

inductive CoverCert where
  | cut (i : Nat)
  | short
  | leaf (i : Nat)
  | fork (children : List CoverCert)
  deriving Inhabited

/-- A hint is untrusted data: every pruning reason is checked against QData. -/
def checkCover (S : List Slot) (P : List Nat) (c : CoverCert) : Bool :=
  match c with
  | .cut i =>
    if hi : i < cuts.length then
      decide (cuts[i].2 < (P.filter (fun x => decide (x ∈ cuts[i].1))).length)
    else false
  | .short => decide (P.length + capacity S < 17 ∨ 17 < P.length)
  | .leaf i =>
    if hi : i < survivors.length then decide (P.length = 17 ∧ P.Perm survivors[i])
    else false
  | .fork cs =>
    match S with
    | [] => false
    | (x,a)::T => (List.range (a+1)).all (fun w =>
        checkCover T (P ++ List.replicate w x) (cs[w]?.getD .short))
termination_by S.length

theorem checkCover_sound {S : List Slot} {P R : List Nat} {c : CoverCert}
    (hv : checkCover S P c = true) (hd : R ⊆ S.map Prod.fst)
    (hc : Caps S R) (hm : Meets (P++R)) :
    ∃ M ∈ survivors, (P++R).Perm M := by
  induction S generalizing P R c with
  | nil =>
    cases c with
    | fork cs => simp [checkCover] at hv
    | short =>
      have hr := length_le_capacity hd hc
      have hn := hm.1
      simp only [List.length_append] at hn
      have hv' : P.length + capacity [] < 17 ∨ 17 < P.length := by simpa [checkCover] using hv
      omega
    | cut i =>
      simp only [checkCover] at hv
      split at hv
      next hi =>
        have hv' := of_decide_eq_true hv
        have hb := hm.2.2 cuts[i] (List.getElem_mem hi)
        simp only [List.filter_append,List.length_append] at hb
        omega
      next => contradiction
    | leaf i =>
      simp only [checkCover] at hv
      split at hv
      next hi =>
        have hv' := of_decide_eq_true hv
        have hn := hm.1
        simp only [List.length_append] at hn
        have hr : R = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨survivors[i],List.getElem_mem hi,by simpa [hr] using hv'.2⟩
      next => contradiction
  | cons z S ih =>
    rcases z with ⟨x,a⟩
    cases c with
    | short =>
      have hr := length_le_capacity hd hc
      have hn := hm.1
      simp only [List.length_append] at hn
      have hv' : P.length + capacity ((x,a)::S) < 17 ∨ 17 < P.length := by simpa [checkCover] using hv
      omega
    | cut i =>
      simp only [checkCover] at hv
      split at hv
      next hi =>
        have hv' := of_decide_eq_true hv
        have hb := hm.2.2 cuts[i] (List.getElem_mem hi)
        simp only [List.filter_append,List.length_append] at hb
        omega
      next => contradiction
    | leaf i =>
      simp only [checkCover] at hv
      split at hv
      next hi =>
        have hv' := of_decide_eq_true hv
        have hn := hm.1
        simp only [List.length_append] at hn
        have hr : R = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨survivors[i],List.getElem_mem hi,by simpa [hr] using hv'.2⟩
      next => contradiction
    | fork cs =>
      simp only [checkCover] at hv
      have hw : R.count x ∈ List.range (a+1) := by
        apply List.mem_range.mpr
        have h := hc (x,a) (by simp)
        change R.count x ≤ a at h
        omega
      have hv' := List.all_eq_true.mp hv (R.count x) hw
      have hp : ((P ++ List.replicate (R.count x) x) ++
          R.filter (fun b => !(b == x))).Perm (P++R) := by
        simpa only [List.append_assoc] using (split_perm R x).append_left P
      obtain ⟨M,hM,hpM⟩ := ih hv' (residual_domain hd) (residual_caps hc)
        (meets_perm hp.symm hm)
      exact ⟨M,hM,hp.symm.trans hpM⟩

end Mission53.RR.Q321
