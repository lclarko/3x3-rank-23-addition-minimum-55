import Signal
namespace Signal
open AddLB

variable {P : SLP} {V : Words} {n i x : Nat}

def Alone (V : Words) (x : Nat) : Prop :=
  ∀ a b, V a → V b → (a ^^^ b) = x → a=0 ∨ b=0

theorem input_of_alone (wf : WF n P) (hx : IsVal n P x)
    (alone : Alone V x) (sub : ∀ y, IsVal n P y → V y) :
    ∃ i, i<n ∧ x=2^i := by
  induction P with
  | nil =>
    obtain ⟨i,h,rfl⟩ := hx
    have hi : i<n := by simpa using h
    exact ⟨i,hi,val_input _ _ hi⟩
  | cons t P ih =>
    obtain ⟨u,v⟩ := t
    obtain ⟨a,b,c⟩ := show u<n+P.length ∧ v<n+P.length ∧ WF n P from wf
    have old : ∀ y, IsVal n P y → V y := by
      rintro y ⟨k,h,rfl⟩
      exact sub _ ⟨k,by simp only [List.length_cons];omega,val_cons_lt n u v P h⟩
    obtain ⟨j,h,g⟩ := hx
    by_cases last : j = n+P.length
    · subst j
      rw [val_head] at g
      rcases alone _ _ (old _ ⟨u,a,rfl⟩) (old _ ⟨v,b,rfl⟩) g with ha|hb
      · rw [ha,Nat.zero_xor] at g
        exact ih c ⟨v,b,g⟩ old
      · rw [hb,Nat.xor_zero] at g
        exact ih c ⟨u,a,g⟩ old
    · simp only [List.length_cons] at h
      have k : j<n+P.length := by omega
      rw [val_cons_lt n u v P k] at g
      exact ih c ⟨j,k,g⟩ old

theorem bit_of_alone (wf : WF n P) (alone : Alone V (2^i))
    (sub : ∀ y, IsVal n P y → V y) (hx : IsVal n P x)
    (hit : x.testBit i = true) : x=2^i := by
  induction P generalizing x with
  | nil =>
    obtain ⟨k,h,rfl⟩ := hx
    have le : k < n := by simpa using h
    rw [val_input n _ le] at hit ⊢
    simp [Nat.testBit_two_pow] at hit
    rw [hit]
  | cons t P ih =>
    obtain ⟨u,v⟩ := t
    obtain ⟨a,b,c⟩ := show u<n+P.length ∧ v<n+P.length ∧ WF n P from wf
    have old : ∀ y, IsVal n P y → V y := by
      rintro y ⟨k,h,rfl⟩
      exact sub _ ⟨k,by simp only [List.length_cons];omega,val_cons_lt n u v P h⟩
    have w := sub x hx
    obtain ⟨j,h,rfl⟩ := hx
    by_cases last : j = n+P.length
    · subst j
      rw [val_head] at hit w ⊢
      have live : (val n P u ^^^ val n P v) ≠ 0 := fun eq => by
        rw [eq,Nat.zero_testBit] at hit
        contradiction
      rw [Nat.testBit_xor] at hit
      have pa : IsVal n P (val n P u) := ⟨u,a,rfl⟩
      have pb : IsVal n P (val n P v) := ⟨v,b,rfl⟩
      by_cases ha : (val n P u).testBit i = true
      · have k := ih c old pa ha
        have o := (alone _ _ w (old _ pb) (by rw [cancel];exact k)).resolve_left live
        rw [o,Nat.xor_zero,k]
      · have hb : (val n P v).testBit i = true := by simpa [ha] using hit
        have k := ih c old pb hb
        have o := (alone _ _ w (old _ pa) (by rw [Nat.xor_comm (val n P u),cancel];exact k)).resolve_left live
        rw [o,Nat.zero_xor,k]
    · simp only [List.length_cons] at h
      have k : j<n+P.length := by omega
      rw [val_cons_lt n u v P k] at hit ⊢
      exact ih c old ⟨j,k,rfl⟩ hit

/-- If a wire is not the sum of two nonzero wires, it is an input coordinate and
    no other wire uses it. The two summands need not occur before the wire. -/
theorem isolated (wf : WF n P) (hx : IsVal n P x) (alone : Alone (IsVal n P) x) :
    ∃ i, i<n ∧ x=2^i ∧ ∀ y, IsVal n P y → y.testBit i = true → y=x := by
  obtain ⟨i,hi,rfl⟩ := input_of_alone wf hx alone (fun _ h => h)
  exact ⟨i,hi,rfl,fun _ h hit => bit_of_alone wf alone (fun _ h => h) h hit⟩
end Signal
#print axioms Signal.isolated
