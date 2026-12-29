import Packing
namespace Signal
open AddLB

def Triangle (w : List Nat) : Prop := ∃ a∈w, ∃ b∈w, (a ^^^ b)∈w
def start (n : Nat) := 0 :: (List.range n).map (fun i => 2^i)

variable {n : Nat} {P : SLP} {K : Words} {A : List Nat}

/-- With no literal triangle among A, a gate can only copy an existing
    residue or give zero if all other words on the tape vanish modulo K. -/
theorem unit_colors (wf : WF n P) (lin : Linear K) (no : ¬ Triangle A)
    (colors : ∀ a, IsVal n P a → K a ∨ a∈A) :
    ∀ a, IsVal n P a → ∃ b∈start n, K (a ^^^ b) := by
  induction P with
  | nil =>
    rintro _ ⟨k,h,rfl⟩
    have lo : k<n := by simpa using h
    refine ⟨2^k,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range.mpr lo,rfl⟩),?_⟩
    rw [val_input _ _ lo,Nat.xor_self]
    exact lin.zero
  | cons t P ih =>
    obtain ⟨u,v⟩ := t
    obtain ⟨a,b,c⟩ := show u<n+P.length ∧ v<n+P.length ∧ WF n P from wf
    have old : ∀ y, IsVal n P y → K y ∨ y∈A := by
      rintro y ⟨k,h,rfl⟩
      exact colors _ ⟨k,by simp only [List.length_cons];omega,val_cons_lt n u v P h⟩
    intro y hy
    have ar := colors y hy
    obtain ⟨j,h,rfl⟩ := hy
    by_cases last : j = n+P.length
    · subst j
      rw [val_head] at ar ⊢
      have pa : IsVal n P (val n P u) := ⟨u,a,rfl⟩
      have pb : IsVal n P (val n P v) := ⟨v,b,rfl⟩
      rcases ar with k | k
      · exact ⟨0,List.mem_cons_self,by rw [Nat.xor_zero];exact k⟩
      rcases old _ pa with hu|hu
      · obtain ⟨t,d,g⟩ := ih c old _ pb
        exact ⟨t,d,by rw [Nat.xor_assoc]; exact lin.add hu g⟩
      rcases old _ pb with hv|hv
      · obtain ⟨t,d,g⟩ := ih c old _ pa
        exact ⟨t,d,by rw [Nat.xor_comm (val n P u),Nat.xor_assoc];exact lin.add hv g⟩
      exact (no ⟨_,hu,_,hv,k⟩).elim
    · simp only [List.length_cons] at h
      have k : j<n+P.length := by omega
      rw [val_cons_lt n u v P k]
      exact ih c old _ ⟨j,k,rfl⟩

theorem triangle_bound (x helper : Nat) (wf : WF n P)
    (valAll : ∀ y∈A, IsVal n P y)
    (other : ∀ a, IsVal n P a → a∈sums [x,helper] ∨ a∈A)
    (distinct : (0::A).Nodup)
    (apart : ∀ a∈(0::A), ∀ b∈(0::A), (a ^^^ b)≠x)
    (no : ¬Triangle A) : A.length ≤ 2*n+1 := by
  let r := 0::A
  let shift := fun a => a ^^^ x
  let K := fun a => a∈sums [x,helper]
  have lin : Linear K := closed_sums _
  have vanishes : K x := one_sum (by simp)
  have basic : ∀a∈r, ∃b∈start n, K (a ^^^ b) := by
    intro a h
    rcases List.mem_cons.mp h with ha|ha
    · subst a
      exact ⟨0,List.mem_cons_self,lin.zero⟩
    · exact unit_colors wf lin no other _ (valAll a ha)
  have nod : (r ++ r.map shift).Nodup := by
    refine List.nodup_append.mpr ⟨distinct,?_,?_⟩
    · apply List.Pairwise.map shift _ distinct
      intro a b ne e
      have k := congrArg shift e
      simp only [shift,cancel] at k
      exact ne k
    · intro a ha b hb e
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      apply apart a ha y hy
      rw [e]
      unfold shift
      rw [Nat.xor_comm y,cancel]
  have cover : ∀a∈r ++ r.map shift, ∃b∈start n, K (a ^^^ b) := by
    intro a ha
    rcases List.mem_append.mp ha with p|p
    · exact basic a p
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp p
    obtain ⟨b,hb,g⟩ := basic _ hy
    refine ⟨b,hb,?_⟩
    unfold shift
    rw [Nat.xor_comm y,Nat.xor_assoc]
    exact lin.add vanishes g
  have lim := packing (allowed:=sums [x,helper]) lin nod cover (fun _ _ _ _ hit => hit)
  rw [size_sums] at lim
  simp only [start,r,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_range] at lim
  omega

theorem triangle_at_twenty (x helper : Nat) (wf : WF 9 P)
    (valAll : ∀ y∈A, IsVal 9 P y)
    (other : ∀ a, IsVal 9 P a → a∈sums [x,helper] ∨ a∈A)
    (distinct : (0::A).Nodup)
    (apart : ∀ a∈(0::A), ∀ b∈(0::A), (a ^^^ b)≠x)
    (size : A.length=20) : Triangle A := by
  apply Classical.byContradiction
  intro no
  have := triangle_bound x helper wf valAll other distinct apart no
  omega
end Signal
#print axioms Signal.triangle_bound
#print axioms Signal.triangle_at_twenty
