module
public import Mission53.Domain
/-!
A proof of the one-row bound over the binary field. The three rectangular
bounds used are 15 for an axis and 14 for an axis plus one direction.
-/
@[expose] public section
namespace Mission53
open AddLB

def rowSlots (u : Leg) : List (Fin 23) :=
  (List.finRange 23).filter (fun i => decide (64 ≤ u i))

theorem mem_row (u : Leg) (i : Fin 23) :
    i ∈ rowSlots u ↔ 64 ≤ u i := by simp [rowSlots, List.mem_finRange]

/-- In the trace third leg, erase ordinary output row two (column two here). -/
def topPart (x : Nat) : Nat := x &&& 219

def strip (a : Nat) : List Nat :=
  (List.range 512).filter (fun x => decide (topPart x = 0 ∨ topPart x = topPart a))

theorem mem_strip (x a : Nat) : x ∈ strip a ↔
    x < 512 ∧ (topPart x = 0 ∨ topPart x = topPart a) := by
  simp [strip]

def StripCapacity : Prop := ∀ w : Leg, ActiveLeg w →
  ∀ a, a < 512 → occupancy (strip a) w ≤ (if topPart a = 0 then 8 else 9)

def Reads (v : Leg) (J : List (Fin 23)) : Prop :=
  ∀ x, x < 512 → ∀ y, y < 512 →
    (∀ s ∈ J, dot x (v s) = dot y (v s)) → x = y

theorem reads_length {v : Leg} {J : List (Fin 23)} (hr : Reads v J) : 9 ≤ J.length := by
  let f (x k : Nat) := (dot x (v (J.getD k 0))).toNat
  have h : 2^9 ≤ imageProduct (fun _ => [0,1]) J.length := by
    apply bounded_maps _ f
    · intro x _ i _
      unfold f
      cases dot x (v (J.getD i 0)) <;> simp
    · intro x hx y hy he
      apply hr x hx y hy
      intro i hi
      obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hi
      have t := he k hk
      simp only [f, List.getD, List.getElem?_eq_getElem hk, eq, Option.getD] at t
      cases a : dot x (v i) <;> cases b : dot y (v i) <;> simp [a,b] at t ⊢
  have val (n : Nat) : imageProduct (fun _ => [0,1]) n = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [imageProduct,ih,Nat.pow_succ]; rfl
  rw [val] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Reading a coefficient of the last A row with input mask x for B. -/
def reading (u v w : Leg) (x r c t : Nat) : Bool :=
  dot x (ofFin v t) && (ofFin w t).testBit c && (ofFin u t).testBit (6+r)

theorem row_response {u v w : Leg} (hd : IsDecomp u v w) (x : Nat)
    {r c : Nat} (hr : r < 3) (hc : c < 9) :
    xsum (reading u v w x r c) 23 =
      if c%3 = 2 then x.testBit (3*r+c/3) else false := by
  have hh := slice_eq (isDecomp_cyc hd) x c (6+r) hc (by omega)
  unfold reading
  rw [hh]
  unfold slice
  have eq : ∀ a, a < 9 → (x.testBit a && tT a c (6+r)) =
      (if a = 3*r+c/3 then (if c%3 = 2 then x.testBit a else false) else false) := by
    intro a ha
    have z := coord_cyclic ha hr (show c/3 < 3 by omega) (show 2<3 by decide)
      (show c%3 < 3 by omega)
    rw [Nat.div_add_mod] at z
    rw [z]
    by_cases e : a = 3*r+c/3 <;> by_cases g : c%3 = 2 <;> simp [e,g]
  rw [xsum_congr eq]
  exact parity_at (i:=3*r+c/3) (by omega) (fun a => if c%3 = 2 then x.testBit a else false)

theorem low_silent {u v w : Leg} (x r c : Nat) {j : Nat} (hj : j < 23)
    (h : (⟨j,hj⟩ : Fin 23) ∉ rowSlots u) : reading u v w x r c j = false := by
  have he : u ⟨j,hj⟩ < 64 := Nat.lt_of_not_ge (fun e => h ((mem_row _ _).mpr e))
  have hx : u ⟨j,hj⟩ < 2^(6+r) := Nat.lt_of_lt_of_le he
    (Nat.pow_le_pow_right (by decide : 2>0) (show 6 ≤ 6+r by omega))
  simp only [reading, ofFin_lt u hj, Nat.testBit_lt_two_pow hx, Bool.and_false]

theorem reads_all {u v w : Leg} (hd : IsDecomp u v w) : Reads v (rowSlots u) := by
  intro x hx y hy he
  apply bit_bound_ext (n:=9) hx hy
  intro a ha
  have hc : 3*(a%3)+2 < 9 := by omega
  have eq : ∀ j, j < 23 → reading u v w x (a/3) (3*(a%3)+2) j =
      reading u v w y (a/3) (3*(a%3)+2) j := by
    intro j hj
    by_cases t : (⟨j,hj⟩ : Fin 23) ∈ rowSlots u
    · unfold reading
      rw [ofFin_lt v hj, he _ t]
    · rw [low_silent _ _ _ hj t, low_silent _ _ _ hj t]
  have h := xsum_congr eq
  rw [row_response hd x (by omega) hc, row_response hd y (by omega) hc] at h
  have e : (3*(a%3)+2)%3 = 2 := by omega
  have f : (3*(a%3)+2)/3 = a%3 := by omega
  rwa [ite_eq_left e, ite_eq_left e, f, Nat.div_add_mod] at h


theorem isolate {n i : Nat} (hi : i < n) (f g : Nat → Bool)
    (h : xsum f n = xsum g n)
    (same : ∀ t, t < n → t ≠ i → f t = g t) : f i = g i := by
  have eq : ∀ t, t < n → (f t ^^ g t) = if t = i then (f t ^^ g t) else false := by
    intro t ht
    by_cases e : t = i
    · simp [e]
    · simp [e, same t ht e]
  have hx := xsum_congr eq
  rw [parity_split, h, Bool.xor_self, parity_at hi (fun t => f t ^^ g t)] at hx
  cases a : f i <;> cases b : g i <;> simp [a,b] at hx ⊢

theorem row_bit {u : Leg} {i : Fin 23} (hi : i ∈ rowSlots u) (hb : u i < 512) :
    ∃ r, r < 3 ∧ (u i).testBit (6+r) = true := by
  have key : ∀ x : Fin 512, 64 ≤ x.val → ∃ r : Fin 3,
      x.val.testBit (6+r.val) = true := by decide +kernel
  obtain ⟨r,hr⟩ := key ⟨u i,hb⟩ ((mem_row _ _).mp hi)
  exact ⟨r.val,r.isLt,hr⟩

theorem top_witness {x y : Nat} (hx : x < 512) (hy : y < 512)
    (ne : topPart x ≠ topPart y) :
    ∃ c, c < 9 ∧ c%3 ≠ 2 ∧ x.testBit c ≠ y.testBit c := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply Nat.eq_of_testBit_eq
  intro c
  simp only [topPart, Nat.testBit_and]
  by_cases lt : c < 9
  · by_cases e : c%3 = 2
    · have ha : ∀ k, k < 9 → k%3 = 2 → (219 : Nat).testBit k = false := by decide
      simp [ha c lt e]
    · have hh : x.testBit c = y.testBit c :=
        Decidable.byContradiction fun he => no ⟨c,lt,e,he⟩
      rw [hh]
  · have h : 2^9 ≤ 2^c := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy h)]

theorem has_top {x : Nat} (hx : x < 512) (he : topPart x ≠ 0) :
    ∃ c, c < 9 ∧ c%3 ≠ 2 ∧ x.testBit c = true := by
  obtain ⟨c,hc,h,g⟩ := top_witness hx (show 0 < 512 by decide)
    (show topPart x ≠ topPart 0 from he)
  exact ⟨c,hc,h,by simpa using g⟩

/-- A nonzero off-row coefficient gives a parity check. Recover one reading
when every other reading touched by that check is known. -/
theorem recover {u v w : Leg} (hd : IsDecomp u v w) {i : Fin 23}
    (hi : i ∈ rowSlots u) {c : Nat} (hc : c < 9) (off : c%3 ≠ 2)
    (hit : (w i).testBit c = true) {x y : Nat}
    (same : ∀ j ∈ rowSlots u, j ≠ i → (w j).testBit c = true →
      dot x (v j) = dot y (v j)) :
    dot x (v i) = dot y (v i) := by
  obtain ⟨r,hr,bit⟩ := row_bit hi (hd.1 i).1
  have he : xsum (reading u v w x r c) 23 = xsum (reading u v w y r c) 23 := by
    rw [row_response hd x hr hc,row_response hd y hr hc]
    simp [off]
  have p : ∀ t, t < 23 → t ≠ i.val →
      reading u v w x r c t = reading u v w y r c t := by
    intro t ht ne
    by_cases h : (⟨t,ht⟩ : Fin 23) ∈ rowSlots u
    · unfold reading
      rw [ofFin_lt v ht,ofFin_lt w ht]
      cases e : (w ⟨t,ht⟩).testBit c with
      | false => simp
      | true => rw [same _ h (fun g => ne (congrArg Fin.val g)) e]
    · rw [low_silent _ _ _ ht h,low_silent _ _ _ ht h]
  have eq := isolate i.isLt _ _ he p
  simp only [reading, ofFin_lt _ i.isLt, hit, bit, Bool.and_true] at eq
  exact eq

theorem one_loss {u v w : Leg} (hd : IsDecomp u v w) {i : Fin 23}
    (hi : i ∈ rowSlots u) (h : topPart (w i) ≠ 0) : 10 ≤ (rowSlots u).length := by
  obtain ⟨c,hc,off,hit⟩ := has_top (hd.1 i).2.2 h
  have he : Reads v ((rowSlots u).erase i) := by
    intro x hx y hy same
    have eq : dot x (v i) = dot y (v i) :=
      recover hd hi hc off hit (fun t ht neq _ => same t ((List.mem_erase_of_ne neq).mpr ht))
    apply reads_all hd x hx y hy
    intro t ht
    by_cases e : t = i
    · subst t; exact eq
    · exact same t ((List.mem_erase_of_ne e).mpr ht)
  have l := reads_length he
  rw [List.length_erase_of_mem hi] at l
  omega

theorem two_loss {u v w : Leg} (hd : IsDecomp u v w) {i j : Fin 23}
    (hi : i ∈ rowSlots u) (hj : j ∈ rowSlots u)
    (hj' : topPart (w j) ≠ 0) {c : Nat} (hc : c < 9) (off : c%3 ≠ 2)
    (hit : (w i).testBit c = true) (silent : (w j).testBit c = false) :
    11 ≤ (rowSlots u).length := by
  obtain ⟨d,hd',off',hit'⟩ := has_top (hd.1 j).2.2 hj'
  have ne : j ≠ i := fun e => by rw [e,hit] at silent; contradiction
  have he : Reads v (((rowSlots u).erase i).erase j) := by
    intro x hx y hy same
    have known : ∀ t ∈ rowSlots u, t ≠ i → t ≠ j → dot x (v t) = dot y (v t) := by
      intro t ht it jt
      exact same t ((List.mem_erase_of_ne jt).mpr ((List.mem_erase_of_ne it).mpr ht))
    have first : dot x (v i) = dot y (v i) := by
      apply recover hd hi hc off hit
      intro t ht it seen
      exact known t ht it (fun eq => by rw [eq,silent] at seen; contradiction)
    have rest : ∀ t ∈ rowSlots u, t ≠ j → dot x (v t) = dot y (v t) := by
      intro t ht jt
      by_cases eq : t = i
      · subst t; exact first
      · exact known t ht eq jt
    have last : dot x (v j) = dot y (v j) :=
      recover hd hj hd' off' hit' (fun t ht tj _ => rest t ht tj)
    apply reads_all hd x hx y hy
    intro t ht
    by_cases eq : t = j
    · subst t; exact last
    · exact rest t ht eq
  have l := reads_length he
  rw [List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr hj),
      List.length_erase_of_mem hi] at l
  omega


/-- The chosen set of slots lies in a single strip of the third leg. -/
theorem row_in_strip {u v w : Leg} (hd : IsDecomp u v w)
    {a : Nat} (ha : ∀ i ∈ rowSlots u, topPart (w i) = 0 ∨ topPart (w i) = topPart a) :
    (rowSlots u).length ≤ occupancy (strip a) w := by
  have hs : rowSlots u ⊆ (List.finRange 23).filter
      (fun i => decide (w i ∈ strip a)) := by
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _,
      decide_eq_true ((mem_strip _ _).mpr ⟨(hd.1 i).2.2,ha i hi⟩)⟩
  have hnod : (rowSlots u).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  exact hnod.length_le_of_subset hs

theorem row_eleven (strips : StripCapacity) (u : Leg) (hu : ActiveLeg u) :
    11 ≤ (rowSlots u).length := by
  obtain ⟨v,w,hd,live⟩ := hu
  have active : ActiveLeg w :=
    ⟨u,v,isDecomp_cyc (isDecomp_cyc hd),fun s =>
      ⟨(live s).2.2,(live s).1,(live s).2.1⟩⟩
  by_cases h : ∃ i ∈ rowSlots u, topPart (w i) ≠ 0
  · obtain ⟨i,hi,ni⟩ := h
    have ten := one_loss hd hi ni
    have existsOther : ∃ j ∈ rowSlots u,
        topPart (w j) ≠ 0 ∧ topPart (w j) ≠ topPart (w i) := by
      apply Classical.byContradiction
      intro no
      have hle := row_in_strip hd (a:=w i) (fun j hj => by
        by_cases e : topPart (w j) = 0
        · exact Or.inl e
        · exact Or.inr (Decidable.byContradiction (fun f => no ⟨j,hj,e,f⟩)))
      have small := strips w active (w i) (hd.1 i).2.2
      rw [ite_eq_right ni] at small
      omega
    obtain ⟨j,hj,nj,diff⟩ := existsOther
    obtain ⟨c,hc,off,d⟩ := top_witness (hd.1 j).2.2 (hd.1 i).2.2 diff
    cases h1 : (w j).testBit c <;> cases h2 : (w i).testBit c
    · exact (d (h1.trans h2.symm)).elim
    · exact two_loss hd hi hj nj hc off h2 h1
    · exact two_loss hd hj hi ni hc off h1 h2
    · exact (d (h1.trans h2.symm)).elim
  · have hle := row_in_strip hd (a:=0) (fun j hj =>
      Or.inl (Decidable.byContradiction (fun f => h ⟨j,hj,f⟩)))
    have small := strips w active 0 (by decide)
    have nine := reads_length (reads_all hd)
    have zero : topPart 0 = 0 := by decide
    rw [ite_eq_left zero] at small
    omega

end Mission53
#print axioms Mission53.row_eleven
