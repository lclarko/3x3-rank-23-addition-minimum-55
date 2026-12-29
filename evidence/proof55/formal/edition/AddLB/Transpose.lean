module
public import AddLB.SLP
/-! # AddLB.Transpose: the transposition principle for XOR circuits (Tellegen; BCS Thm 13.20)

A matrix `M` in `F2^{p × q}` is given by its rows `r 0, ..., r (p-1)`, each a `q`-bit mask; its columns are the
`p`-bit masks `colOf p r j` (bit `i` of column `j` is bit `j` of row `i`). An SLP over `q` unit inputs whose values
contain every row is a linear computation of `M` (outputs `M x`); an SLP over `p` inputs whose values contain every
column is a computation of `M^T`.

**Theorem (`transpose`).** If `M` has no zero column, every SLP computing the rows of `M` with `g` gates gives an SLP
computing the columns of `M` with at most `g + p - q` gates (stated without subtraction: `|Q| + q ≤ g + p`).

**Proof (graph reversal, as a register machine).** Keep one register per node of the original program (`q` inputs,
then the gates); a register holds a symbolic operand of the new program (`none` = the zero vector).
1. *Injection*: for every output `i`, XOR the new input `e_i` into the register of the node that computes row `i`.
2. *Reversed gates*: for the gates from last to first, gate `h = a ⊕ b`: XOR the content of register `h` into the
   registers `a` and `b` (the reversed edges `h → a`, `h → b`).
3. Register `j < q` (an original input) now holds column `j`.
XOR-ing into an empty register is a copy (free); otherwise one gate is emitted. Correctness: the pairing
`phiG (values of the original nodes) (register contents) j (number of live nodes)` equals column `j` at every stage
(`inject_spec`, `gatePhase_spec`). Count: `|Q| + #{filled registers among the live nodes}` grows by at most one per
reversed gate and by one per injection, so `|Q| + q ≤ g + p` once all `q` input registers are filled; they are filled
because the columns are nonzero. Duplicate rows, rows equal to an input, duplicate columns and unit columns need no
special treatment: the bound holds for the program built, and the column side only asks that every column be a value.

`transposition_principle` adds the reverse inequality (for `M` also without zero rows), i.e. `L(M^T) = L(M) + p - q`
for the set-SLP cost. -/
@[expose] public section

namespace AddLB

/-- column `j` of the matrix with rows `r 0, ..., r (p-1)` (a `p`-bit mask) -/
def colOf (p : Nat) (r : Nat → Nat) (j : Nat) : Nat := bsum (fun i => (r i).testBit j) p

/-- state of the reversed construction: the new program (over `p` inputs) and one register per original node -/
structure TState where
  Q : SLP
  reg : Nat → Option Nat

/-- the empty state -/
def TState.init : TState := ⟨[], fun _ => none⟩

/-- XOR operand `src` into register `c` -/
def addTo (p : Nat) (c : Nat) (src : Option Nat) (st : TState) : TState :=
  ⟨(xorIn p st.Q (st.reg c) src).2, upd st.reg c (xorIn p st.Q (st.reg c) src).1⟩

/-- the vector held by register `c` -/
def TState.S (p : Nat) (st : TState) (c : Nat) : Nat := ov p st.Q (st.reg c)

/-- the state is sound: the program is well formed and every register is a valid operand -/
def TState.Ok (p : Nat) (st : TState) : Prop := WF p st.Q ∧ ∀ c, Valid p st.Q (st.reg c)

/-- step 1: inject the new inputs `e_0, ..., e_{i-1}` at the nodes `sel 0, ..., sel (i-1)` -/
def inject (p : Nat) (sel : Nat → Nat) : Nat → TState → TState
  | 0, st => st
  | i + 1, st => addTo p (sel i) (some i) (inject p sel i st)

/-- step 2: the reversed gates, from the newest gate (the list head) to the oldest -/
def gatePhase (p q : Nat) : SLP → TState → TState
  | [], st => st
  | (a, b) :: R, st => gatePhase p q R (addTo p b (st.reg (q + R.length)) (addTo p a (st.reg (q + R.length)) st))

/-! ## One `addTo` step -/

theorem addTo_ext (p c : Nat) (src : Option Nat) (st : TState) : Ext p st.Q (addTo p c src st).Q :=
  xorIn_ext p st.Q (st.reg c) src

theorem addTo_ok (p c : Nat) (src : Option Nat) (st : TState) (hst : st.Ok p) (hsrc : Valid p st.Q src) :
    (addTo p c src st).Ok p := by
  refine ⟨xorIn_wf p st.Q hst.1 (st.reg c) src (hst.2 c) hsrc, fun x => ?_⟩
  show Valid p (xorIn p st.Q (st.reg c) src).2 (upd st.reg c (xorIn p st.Q (st.reg c) src).1 x)
  by_cases hx : x = c
  · subst hx
    rw [upd_same]
    exact xorIn_valid p st.Q (st.reg x) src (hst.2 x) hsrc
  · rw [upd_ne _ _ hx]
    exact valid_ext (xorIn_ext p st.Q (st.reg c) src) (hst.2 x)

/-- `addTo` adds the value of `src` to register `c` and leaves the other registers alone -/
theorem addTo_S (p c : Nat) (src : Option Nat) (st : TState) (hst : st.Ok p) (hsrc : Valid p st.Q src) (x : Nat) :
    (addTo p c src st).S p x = upd (st.S p) c (st.S p c ^^^ ov p st.Q src) x := by
  show ov p (xorIn p st.Q (st.reg c) src).2 (upd st.reg c (xorIn p st.Q (st.reg c) src).1 x) = _
  by_cases hx : x = c
  · subst hx
    rw [upd_same, upd_same]
    exact xorIn_ov p st.Q (st.reg x) src (hst.2 x) hsrc
  · rw [upd_ne _ _ hx, upd_ne _ _ hx]
    exact ov_ext (xorIn_ext p st.Q (st.reg c) src) (hst.2 x)

/-- the gate count of one `addTo` into a live register -/
theorem addTo_count (p c : Nat) (src : Option Nat) (st : TState) (m : Nat) (hc : c < m) :
    (addTo p c src st).Q.length + cnt (addTo p c src st).reg m = st.Q.length + cnt st.reg m + ind src := by
  show (xorIn p st.Q (st.reg c) src).2.length + cnt (upd st.reg c (xorIn p st.Q (st.reg c) src).1) m = _
  have h1 := xorIn_count p st.Q (st.reg c) src
  have h2 := cnt_upd st.reg c (xorIn p st.Q (st.reg c) src).1 m hc
  omega

/-- the pairing after one `addTo` -/
theorem addTo_phiG (p c : Nat) (src : Option Nat) (st : TState) (hst : st.Ok p) (hsrc : Valid p st.Q src)
    (V : Nat → Nat) (j m : Nat) :
    phiG V ((addTo p c src st).S p) j m =
      phiG V (st.S p) j m ^^^ (if c < m ∧ (V c).testBit j = true then ov p st.Q src else 0) := by
  rw [← phiG_upd V (st.S p) j c (ov p st.Q src) m]
  exact phiG_congr j (fun _ _ => rfl) (fun x _ => addTo_S p c src st hst hsrc x)

/-! ## Step 1: injection -/

theorem inject_spec (p q : Nat) (P : SLP) (sel r : Nat → Nat) (N : Nat)
    (hsel : ∀ i, i < p → sel i < N ∧ val q P (sel i) = r i) :
    ∀ i, i ≤ p →
      (inject p sel i TState.init).Ok p ∧
      (∀ j, phiG (val q P) ((inject p sel i TState.init).S p) j N = bsum (fun i' => (r i').testBit j) i) ∧
      (inject p sel i TState.init).Q.length + cnt (inject p sel i TState.init).reg N ≤ i
  | 0, _ => by
    refine ⟨⟨True.intro, fun _ => True.intro⟩, fun j => ?_, ?_⟩
    · show phiG (val q P) (fun c => ov p [] none) j N = 0
      exact phiG_zero (val q P) j N
    · show 0 + cnt (fun _ => none) N ≤ 0
      simp [cnt_none]
  | i + 1, hi => by
    obtain ⟨hok, hphi, hcnt⟩ := inject_spec p q P sel r N hsel i (Nat.le_of_succ_le hi)
    have hip : i < p := hi
    have hval : Valid p (inject p sel i TState.init).Q (some i) := by
      show i < p + _
      omega
    have hov : ov p (inject p sel i TState.init).Q (some i) = 2 ^ i := val_input p _ hip
    obtain ⟨hselN, hselv⟩ := hsel i hip
    refine ⟨addTo_ok p (sel i) (some i) _ hok hval, fun j => ?_, ?_⟩
    · show phiG (val q P) ((addTo p (sel i) (some i) (inject p sel i TState.init)).S p) j N = _
      rw [addTo_phiG p (sel i) (some i) _ hok hval, hphi j, hov, hselv]
      simp only [bsum]
      congr 1
      by_cases hb : (r i).testBit j = true
      · simp [hb, hselN]
      · simp [hb]
    · show (addTo p (sel i) (some i) (inject p sel i TState.init)).Q.length +
          cnt (addTo p (sel i) (some i) (inject p sel i TState.init)).reg N ≤ i + 1
      rw [addTo_count p (sel i) (some i) _ N hselN]
      simp only [ind]
      omega

/-! ## Step 2: the reversed gates -/

theorem gatePhase_spec (p q : Nat) (col : Nat → Nat) :
    ∀ (R : SLP) (st : TState), WF q R → st.Ok p →
      (∀ j, phiG (val q R) (st.S p) j (q + R.length) = col j) →
      (gatePhase p q R st).Ok p ∧
      (∀ j, phiG (val q []) ((gatePhase p q R st).S p) j q = col j) ∧
      (gatePhase p q R st).Q.length + cnt (gatePhase p q R st).reg q ≤
        st.Q.length + cnt st.reg (q + R.length) + R.length
  | [], st, _, hok, hphi => by
    refine ⟨hok, fun j => ?_, ?_⟩
    · show phiG (val q []) (st.S p) j q = col j
      have := hphi j
      simpa using this
    · show st.Q.length + cnt st.reg q ≤ st.Q.length + cnt st.reg (q + 0) + 0
      simp
  | (a, b) :: R, st, hR, hok, hphi => by
    obtain ⟨ha, hb, hR'⟩ := hR
    -- h = q + R.length is the index of the head gate
    have hsrc : Valid p st.Q (st.reg (q + R.length)) := hok.2 _
    have hok1 := addTo_ok p a (st.reg (q + R.length)) st hok hsrc
    have hsrc1 : Valid p (addTo p a (st.reg (q + R.length)) st).Q (st.reg (q + R.length)) :=
      valid_ext (addTo_ext p a _ st) hsrc
    have hok2 := addTo_ok p b (st.reg (q + R.length)) _ hok1 hsrc1
    have hX1 : ov p (addTo p a (st.reg (q + R.length)) st).Q (st.reg (q + R.length)) = st.S p (q + R.length) :=
      ov_ext (addTo_ext p a _ st) hsrc
    -- the pairing for the remaining program
    have hphi2 : ∀ j, phiG (val q R)
        ((addTo p b (st.reg (q + R.length)) (addTo p a (st.reg (q + R.length)) st)).S p) j (q + R.length) = col j := by
      intro j
      rw [addTo_phiG p b _ _ hok1 hsrc1, addTo_phiG p a _ _ hok hsrc, hX1]
      have hstS : ov p st.Q (st.reg (q + R.length)) = st.S p (q + R.length) := rfl
      rw [hstS, ← hphi j]
      have hlen : q + ((a, b) :: R).length = (q + R.length) + 1 := by simp; omega
      rw [hlen]
      simp only [phiG]
      rw [val_head q a b R]
      have hcongr : phiG (val q ((a, b) :: R)) (st.S p) j (q + R.length) = phiG (val q R) (st.S p) j (q + R.length) :=
        phiG_congr j (fun c hc => val_cons_lt q a b R hc) (fun _ _ => rfl)
      rw [hcongr, Nat.testBit_xor, ite_xor_mask]
      have hA : (a < q + R.length ∧ (val q R a).testBit j = true) ↔ (val q R a).testBit j = true :=
        ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
      have hB : (b < q + R.length ∧ (val q R b).testBit j = true) ↔ (val q R b).testBit j = true :=
        ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
      rw [ite_cond_congr (propext hA), ite_cond_congr (propext hB)]
      ac_rfl
    obtain ⟨hokF, hphiF, hcntF⟩ := gatePhase_spec p q col R _ hR' hok2 hphi2
    refine ⟨hokF, hphiF, ?_⟩
    have hc1 := addTo_count p a (st.reg (q + R.length)) st (q + R.length) ha
    have hc2 := addTo_count p b (st.reg (q + R.length)) (addTo p a (st.reg (q + R.length)) st) (q + R.length) hb
    have hcs : cnt st.reg (q + ((a, b) :: R).length) = cnt st.reg (q + R.length) + ind (st.reg (q + R.length)) := by
      have : q + ((a, b) :: R).length = (q + R.length) + 1 := by simp; omega
      rw [this]
      rfl
    have hind : ind (st.reg (q + R.length)) ≤ 1 := by
      cases st.reg (q + R.length) <;> simp [ind]
    show (gatePhase p q R _).Q.length + cnt (gatePhase p q R _).reg q ≤
      st.Q.length + cnt st.reg (q + ((a, b) :: R).length) + ((a, b) :: R).length
    rw [hcs]
    simp only [List.length_cons]
    omega

/-! ## The transposition theorem -/

/-- **Transposition, core form** (outputs located by `sel`). -/
theorem transpose_core (p q : Nat) (P : SLP) (hP : WF q P) (sel r : Nat → Nat)
    (hsel : ∀ i, i < p → sel i < q + P.length ∧ val q P (sel i) = r i)
    (hcol : ∀ j, j < q → colOf p r j ≠ 0) :
    ∃ Q : SLP, WF p Q ∧ Q.length + q ≤ P.length + p ∧ ∀ j, j < q → IsVal p Q (colOf p r j) := by
  obtain ⟨hok1, hphi1, hcnt1⟩ := inject_spec p q P sel r (q + P.length) hsel p (Nat.le_refl p)
  obtain ⟨hok2, hphi2, hcnt2⟩ := gatePhase_spec p q (colOf p r) P (inject p sel p TState.init) hP hok1 hphi1
  -- the final state
  have hS : ∀ j, j < q → (gatePhase p q P (inject p sel p TState.init)).S p j = colOf p r j := by
    intro j hj
    have h := hphi2 j
    have hu := phiG_units q ((gatePhase p q P (inject p sel p TState.init)).S p) j q (Nat.le_refl q)
    have hv : val q [] = fun c => if c < q then 2 ^ c else 0 := rfl
    rw [hv, hu] at h
    simpa [hj] using h
  have hfill : ∀ j, j < q → (gatePhase p q P (inject p sel p TState.init)).reg j ≠ none := by
    intro j hj hnone
    apply hcol j hj
    rw [← hS j hj]
    show ov p _ ((gatePhase p q P (inject p sel p TState.init)).reg j) = 0
    rw [hnone]
    rfl
  refine ⟨(gatePhase p q P (inject p sel p TState.init)).Q, hok2.1, ?_, fun j hj => ?_⟩
  · rw [cnt_full _ q hfill] at hcnt2
    omega
  · have hne : (gatePhase p q P (inject p sel p TState.init)).S p j ≠ 0 := by
      rw [hS j hj]; exact hcol j hj
    obtain ⟨v, hv⟩ := ov_ne_zero hne
    have hvalid := hok2.2 j
    rw [hv] at hvalid
    refine ⟨v, hvalid, ?_⟩
    have := hS j hj
    simp only [TState.S, hv] at this
    exact this

/-- **Transposition principle, the inequality used** (`L(M^T) ≤ L(M) + p - q`): if no column of the `p × q` matrix
with rows `r 0, ..., r (p-1)` is zero, every SLP over `q` inputs computing all the rows gives an SLP over `p` inputs
computing all the columns, with `|Q| + q ≤ |P| + p`. -/
theorem transpose (p q : Nat) (r : Nat → Nat) (P : SLP)
    (hP : Computes q P (fun x => ∃ i, i < p ∧ r i = x))
    (hcol : ∀ j, j < q → colOf p r j ≠ 0) :
    ∃ Q : SLP, Computes p Q (fun x => ∃ j, j < q ∧ colOf p r j = x) ∧ Q.length + q ≤ P.length + p := by
  have hex : ∀ i, i < p → ∃ v, v < q + P.length ∧ val q P v = r i := fun i hi => hP.2 (r i) ⟨i, hi, rfl⟩
  let sel : Nat → Nat := fun i => if h : i < p then Classical.choose (hex i h) else 0
  have hsel : ∀ i, i < p → sel i < q + P.length ∧ val q P (sel i) = r i := by
    intro i hi
    have hs : sel i = Classical.choose (hex i hi) := by simp [sel, hi]
    rw [hs]
    exact Classical.choose_spec (hex i hi)
  obtain ⟨Q, hQ, hlen, hcols⟩ := transpose_core p q P hP.1 sel r hsel hcol
  refine ⟨Q, ⟨hQ, ?_⟩, hlen⟩
  rintro x ⟨j, hj, rfl⟩
  exact hcols j hj

/-- the columns of the columns are the rows (for rows of width `q`) -/
theorem colOf_colOf (p q : Nat) (r : Nat → Nat) {i : Nat} (hi : i < p) (hr : r i < 2 ^ q) :
    colOf q (colOf p r) i = r i := by
  unfold colOf
  have : ∀ j, j < q → (bsum (fun i' => (r i').testBit j) p).testBit i = (r i).testBit j := by
    intro j _
    rw [testBit_bsum]
    simp [hi]
  rw [bsum_congr this]
  exact bsum_testBit hr

/-- **Transposition principle, both directions** (`L(M^T) = L(M) + p - q` for `M` without zero rows or columns):
a program for the rows with `g` gates gives one for the columns with at most `g + p - q` gates, and a program for the
columns with `h` gates gives one for the rows with at most `h + q - p` gates. -/
theorem transposition_principle (p q : Nat) (r : Nat → Nat) (hr : ∀ i, i < p → r i < 2 ^ q)
    (hrow : ∀ i, i < p → r i ≠ 0) (hcol : ∀ j, j < q → colOf p r j ≠ 0) :
    (∀ P : SLP, Computes q P (fun x => ∃ i, i < p ∧ r i = x) →
      ∃ Q : SLP, Computes p Q (fun x => ∃ j, j < q ∧ colOf p r j = x) ∧ Q.length + q ≤ P.length + p) ∧
    (∀ Q : SLP, Computes p Q (fun x => ∃ j, j < q ∧ colOf p r j = x) →
      ∃ P : SLP, Computes q P (fun x => ∃ i, i < p ∧ r i = x) ∧ P.length + p ≤ Q.length + q) := by
  refine ⟨fun P hP => transpose p q r P hP hcol, fun Q hQ => ?_⟩
  have hcol' : ∀ i, i < p → colOf q (colOf p r) i ≠ 0 := by
    intro i hi
    rw [colOf_colOf p q r hi (hr i hi)]
    exact hrow i hi
  obtain ⟨P, hP, hlen⟩ := transpose q p (colOf p r) Q hQ hcol'
  refine ⟨P, ⟨hP.1, ?_⟩, hlen⟩
  rintro x ⟨i, hi, rfl⟩
  have := hP.2 (colOf q (colOf p r) i) ⟨i, hi, rfl⟩
  rw [colOf_colOf p q r hi (hr i hi)] at this
  exact this

end AddLB
