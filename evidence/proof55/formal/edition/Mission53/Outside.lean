module
public import Mission53.Row
/-!
The extra outside slot for a removed input subspace containing a whole row.
The proof changes the decoding vector by an elementary self-map which is the
identity on every projected target and sends an outside summand to zero.
-/
@[expose] public section
namespace Mission53
open AddLB

def swap02 (i j : Nat) : Bool := decide (i+j = 2)

theorem swap02_inv : PairInv swap02 swap02 := by
  unfold PairInv
  have c : ∀ i, i < 3 → ∀ j, j < 3 →
      xsum (fun a => swap02 i a && swap02 a j) 3 = decide (i=j) := by decide
  exact c

def firstColumn (w : Leg) := fun s => rowChange swap02 (reflect (w s))

theorem column_active {u v w : Leg} (hd : IsDecomp u v w) (hl : ∀ i, Live u v w i) :
    ActiveLeg (firstColumn w) := by
  have a : ActiveLeg w :=
    ⟨u,v,isDecomp_cyc (isDecomp_cyc hd),fun i => ⟨(hl i).2.2,(hl i).1,(hl i).2.1⟩⟩
  exact (Reframe.step _ swap02 swap02 swap02_inv swap02_inv).active
    ((Reframe.transpose _).active a)

theorem column_bit {w : Leg} {s : Fin 23} (hs : s ∈ rowSlots (firstColumn w)) :
    ∃ j, j < 3 ∧ (w s).testBit (3*j) = true := by
  have h : firstColumn w s < 512 := bsum_lt _ 9
  obtain ⟨j,hj,e⟩ := row_bit hs h
  have ht : 6+j < 9 := by omega
  have hi : (6+j)/3 = 2 := by omega
  have hv : (6+j)%3 = j := by omega
  refine ⟨j,hj,?_⟩
  unfold firstColumn rowChange at e
  rw [bit_pack ht,hi,hv] at e
  have ha : 3*j<9 := by omega
  have he : j/3 = 0 := by omega
  have hh : j%3 = j := by omega
  simp only [xsum,swap02] at e
  have h1 : ¬(2+1=2) := by decide
  have h2 : ¬(2+2=2) := by decide
  simp [h1,h2] at e
  unfold reflect at e
  rw [bit_pack (show j < 9 by omega), hh, he, Nat.add_zero] at e
  exact e

def HasRow (S : List Nat) : Prop := ∀ j, j < 3 → 2^j ∈ S

theorem first_zeros {S : List Nat} (hs : HasRow S) {y : Nat}
    (hy : ∀ a ∈ S, dot y a = false) :
    ∀ j, j < 3 → y.testBit j = false := by
  intro j hj
  have h := hy _ (hs j hj)
  have he : ∀ i, i < 9 → (y.testBit i && (2^j : Nat).testBit i) =
      if i = j then y.testBit i else false := by
    intro i _
    rw [Nat.testBit_two_pow]
    by_cases x : i = j
    · simp [x]
    · simp [x, Ne.symm x]
  unfold dot at h
  rw [xsum_congr he,parity_at (i:=j) (by omega) (fun a => y.testBit a)] at h
  exact h

theorem first_unused {S : List Nat} (hs : HasRow S) {y b j : Nat}
    (hy : ∀ a ∈ S, dot y a = false) (_hj : j < 3) :
    slice y b (3*j) = false := by
  have e : ∀ a, a < 9 → (y.testBit a && tT a b (3*j)) = false := by
    intro a ha
    cases h : tT a b (3*j) with
    | false => simp
    | true =>
      obtain ⟨i,s,t,hi,hs',ht,e₁,e₂,e₃⟩ := (tT_spec _ _ _).mp h
      have h3 : a < 3 := by
        have h0 : j = t := by omega
        omega
      simp [first_zeros hs hy a h3]
  unfold slice
  rw [xsum_congr e, parity_false]

def dropOutput (w : Leg) (p : Fin 23) (c : Nat) : Leg :=
  fun i => w i ^^^ (if (w i).testBit c then w p else 0)

theorem drop_bit (w : Leg) (p : Fin 23) (c : Nat) {i : Nat} (hi : i < 23) (r : Nat) :
    (ofFin (dropOutput w p c) i).testBit r = ((ofFin w i).testBit r ^^
      ((ofFin w i).testBit c && (w p).testBit r)) := by
  rw [ofFin_lt _ hi,ofFin_lt w hi,dropOutput,Nat.testBit_xor]
  cases (w ⟨i,hi⟩).testBit c <;> simp

theorem project_drop {S : List Nat} (hs : HasRow S) {u v w : Leg}
    (hd : IsDecomp u v w) (p : Fin 23) {j : Nat} (hj : j < 3) :
    Projected S u v (dropOutput w p (3*j)) := by
  constructor
  · intro i
    refine ⟨(hd.1 i).1,(hd.1 i).2.1,?_⟩
    unfold dropOutput
    apply Nat.xor_lt_two_pow (n:=9) (hd.1 i).2.2
    split
    · exact (hd.1 p).2.2
    · decide
  intro y _ hy b c hb hc
  let a (s k : Nat) := dot y (ofFin u s) && (ofFin v s).testBit b && (ofFin w s).testBit k
  have step : ∀ i, i < 23 →
      (dot y (ofFin u i) && (ofFin v i).testBit b &&
        (ofFin (dropOutput w p (3*j)) i).testBit c) =
      (a i c ^^ (a i (3*j) && (w p).testBit c)) := by
    intro i hi
    rw [drop_bit _ _ _ hi, Bool.and_xor_distrib_left]
    simp only [a,Bool.and_assoc]
  rw [xsum_congr step,parity_split,← right_parity]
  have orig : xsum (fun i => a i c) 23 = slice y b c := slice_eq hd y b c hb hc
  have nul : xsum (fun i => a i (3*j)) 23 = false :=
    (slice_eq hd y b (3*j) hb (by omega)).trans (first_unused hs hy hj)
  simp [orig,nul]


theorem out_or_drop {S : List Nat} (hs : HasRow S) {r : Nat} (rank : QuotientBound S r)
    {u v w : Leg} (hd : IsDecomp u v w) {p : Fin 23}
    (outside : u p ∉ S) {j : Nat} (hj : j < 3)
    (hit : (w p).testBit (3*j) = true) :
    occupancy S u + r + 1 ≤ 23 := by
  let w' := dropOutput w p (3*j)
  have hz : w' p = 0 := by simp [w',dropOutput,hit]
  let J := (List.finRange 23).filter (fun i => decide (u i ∈ S))
  have notMem : p ∉ J := by simp [J,outside]
  have nod : (p :: J).Nodup :=
    List.nodup_cons.mpr ⟨notMem,List.Pairwise.filter _ (List.nodup_finRange _)⟩
  have sub : p :: J ⊆ killed S u v w' := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
    rcases List.mem_cons.mp hi with rfl | mem
    · exact Or.inl fun h => h.2.2 hz
    · exact Or.inr (of_decide_eq_true (List.mem_filter.mp mem).2)
  have len := nod.length_le_of_subset sub
  have qty : (killed S u v w').length + r ≤ 23 :=
    rank u v w' (project_drop hs hd p hj)
  change J.length + r + 1 ≤ 23
  rw [List.length_cons] at len
  omega

/-- The condition r ≥ 13 is what makes the ten-versus-eleven contradiction work. -/
theorem one_extra (strips : StripCapacity) {S : List Nat} (hs : HasRow S)
    {r : Nat} (hr : 13 ≤ r) (rank : QuotientBound S r) {u : Leg} (hu : ActiveLeg u) :
    occupancy S u + r + 1 ≤ 23 := by
  obtain ⟨v,w,hd,hl⟩ := hu
  have base := occupancy_bound hd rank
  by_cases good : occupancy S u + r + 1 ≤ 23
  · exact good
  have seen := row_eleven strips _ (column_active hd hl)
  have hs' : rowSlots (firstColumn w) ⊆
      (List.finRange 23).filter (fun i => decide (u i ∈ S)) := by
    intro i hi
    obtain ⟨j,hj,hit⟩ := column_bit hi
    refine List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩
    exact Decidable.byContradiction fun no => good (out_or_drop hs rank hd no hj hit)
  have nod : (rowSlots (firstColumn w)).Nodup :=
    List.Pairwise.filter _ (List.nodup_finRange 23)
  have bound : (rowSlots (firstColumn w)).length ≤ occupancy S u :=
    nod.length_le_of_subset hs'
  omega

theorem filter_disjoint {α : Type} (p q : α → Bool) (l : List α)
    (hd : ∀ i, p i = true → q i = false) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases e : p a with
    | true =>
      have h := hd _ e
      simp [e,h]
      omega
    | false =>
      cases h : q a <;> simp [e,h] <;> omega

theorem plane_cap (strips : StripCapacity) {u : Leg} (hu : ActiveLeg u)
    {S : List Nat} (hs : ∀ x ∈ S, x < 64) : occupancy S u ≤ 12 := by
  have d : ∀ i, decide (u i ∈ S) = true → decide (64 ≤ u i) = false := by
    intro i h
    exact decide_eq_false (Nat.not_le_of_lt (hs _ (of_decide_eq_true h)))
  have n : occupancy S u + (rowSlots u).length ≤ 23 :=
    Nat.le_trans (filter_disjoint _ _ (List.finRange 23) d) (by simp)
  have rank := row_eleven strips _ hu
  omega

end Mission53
#print axioms Mission53.one_extra
#print axioms Mission53.plane_cap
