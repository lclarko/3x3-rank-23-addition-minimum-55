module
public import Mission53.Xor
/-!
A 3 by 3 matrix weight for each coordinate of the first leg. Coordinates
are in the cyclic tensor convention of AddLB, with bit 3*i+j for U[i,j].
Contracting gives the same 9 by 9 operator in each of three independent lanes.
-/
@[expose] public section
namespace Mission53
open AddLB

/-- Entry i,r of the image of a 9-bit vector under the 3 by 3 array of blocks. -/
def blockAt (B : Nat → Nat) (x i r : Nat) : Bool :=
  xsum (fun j => xsum (fun t => (B (3*i+j)).testBit (3*r+t) && x.testBit (3*j+t)) 3) 3

/-- The 3-bit vector produced by a 3 by 3 matrix on a given input. -/
def applySmall (A x : Nat) : Nat :=
  bsum (fun r => xsum (fun t => A.testBit (3*r+t) && x.testBit t) 3) 3

/-- A 27-bit vector is a triple of vectors of length nine. -/
def lane (x k : Nat) : Nat := bsum (fun q => x.testBit (9*k+q)) 9

/-- For one product slot, first contract its second factor with the input. -/
def feed (v x : Nat) : Nat :=
  bsum (fun t => xsum (fun j => xsum (fun l =>
    v.testBit (3*j+l) && x.testBit (9*l+(3*j+t))) 3) 3) 3

/-- This summary of a slot lies in the image of its one small matrix. -/
def symbol (B : Nat → Nat) (u v x : Nat) : Nat :=
  applySmall (combine B u 9) (feed v x)

theorem coord_cyclic {a i j k l : Nat} (_ha : a < 9) (hi : i < 3) (hj : j < 3)
    (hk : k < 3) (hl : l < 3) :
    tT a (3*j+l) (3*k+i) = decide (a = 3*i+j ∧ l = k) := by
  apply Bool.eq_iff_iff.mpr
  rw [tT_spec, decide_eq_true_eq]
  constructor
  · rintro ⟨i',j',k', hi',hj',hk',e₁,e₂,e₃⟩
    have hjj : j = j' := by omega
    have hkk : k = k' := by omega
    omega
  · rintro ⟨e,rfl⟩
    exact ⟨i,j,l,hi,hj,hl,e,rfl,rfl⟩

/-- One coefficient of the weighted tensor. No invertibility is assumed. -/
theorem coeff {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (B : Nat → Nat) {i j k l : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3) (hl : l < 3)
    (b : Nat) :
    xsum (fun s => (ofFin w s).testBit (3*k+i) &&
      ((combine B (ofFin u s) 9).testBit b && (ofFin v s).testBit (3*j+l))) n =
      if l = k then (B (3*i+j)).testBit b else false := by
  have hb : 3*j+l < 9 := by omega
  have hg : 3*k+i < 9 := by omega
  calc
    _ = xsum (fun s => xsum (fun a =>
          ((ofFin u s).testBit a && (ofFin v s).testBit (3*j+l) &&
            (ofFin w s).testBit (3*k+i)) && (B a).testBit b) 9) n := by
      apply xsum_congr
      intro s _
      simp only [combine_bit, right_parity, left_parity]
      apply xsum_congr
      intro a _
      simp only [Bool.and_assoc, Bool.and_comm]
    _ = xsum (fun a => tT a (3*j+l) (3*k+i) && (B a).testBit b) 9 := by
      rw [parity_swap n 9]
      apply xsum_congr
      intro a ha
      rw [← right_parity, hd.2 a _ _ ha hb hg]
    _ = xsum (fun a => if a = 3*i+j then
          (if l = k then (B a).testBit b else false) else false) 9 := by
      apply xsum_congr
      intro a ha
      rw [coord_cyclic ha hi hj hk hl]
      by_cases he : a = 3*i+j <;> by_cases h : l = k <;> simp [he,h]
    _ = _ := parity_at (i := 3*i+j) (by omega) (fun a => if l = k then (B a).testBit b else false)

theorem symbol_bit (B : Nat → Nat) (u v x : Nat) {r : Nat} (hr : r < 3) :
    (symbol B u v x).testBit r =
    xsum (fun j => xsum (fun t => xsum (fun l =>
      (combine B u 9).testBit (3*r+t) && (v.testBit (3*j+l) && x.testBit (9*l+(3*j+t)))) 3) 3) 3 := by
  unfold symbol applySmall
  rw [bit_pack hr, parity_swap 3 3 (fun j t => xsum (fun l =>
      (combine B u 9).testBit (3*r+t) && (v.testBit (3*j+l) && x.testBit (9*l+(3*j+t)))) 3)]
  apply xsum_congr
  intro t ht
  unfold feed
  rw [bit_pack ht]
  simp only [left_parity]


/-- The matrix made from the weighted expression factors through all slot symbols. -/
theorem transmitted {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (B : Nat → Nat) (x : Nat) {k i r : Nat} (hk : k < 3) (hi : i < 3) (hr : r < 3) :
    xsum (fun s => (ofFin w s).testBit (3*k+i) &&
      (symbol B (ofFin u s) (ofFin v s) x).testBit r) n =
      blockAt B (lane x k) i r := by
  simp only [symbol_bit B _ _ _ hr, left_parity, blockAt]
  rw [parity_swap n 3]
  apply xsum_congr
  intro j hj
  rw [parity_swap n 3]
  apply xsum_congr
  intro t ht
  rw [parity_swap n 3]
  have hq : 3*j+t < 9 := by omega
  unfold lane
  rw [bit_pack hq]
  calc
    _ = xsum (fun l => if l = k then
        (B (3*i+j)).testBit (3*r+t) && x.testBit (9*l+(3*j+t)) else false) 3 := by
      apply xsum_congr
      intro l hl
      have h := congrArg (fun y : Bool => y && x.testBit (9*l+(3*j+t)))
        (coeff hd B hi hj hk hl (3*r+t))
      simp only [right_parity, Bool.and_assoc] at h
      rw [h]
      by_cases e : l = k <;> simp [e]
    _ = _ := parity_at hk (fun l => (B (3*i+j)).testBit (3*r+t) && x.testBit (9*l+(3*j+t)))

/-- Every image belongs to a checked finite list, regardless of the other legs. -/
def smallImages (M : Nat) : List Nat :=
  ((List.range 8).map (applySmall M)).eraseDups

theorem symbol_mem (B : Nat → Nat) (u v x : Nat) :
    symbol B u v x ∈ smallImages (combine B u 9) := by
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  exact ⟨feed v x, List.mem_range.mpr (bsum_lt _ 3), rfl⟩

/-- Left cancellation of the 9 by 9 block matrix on binary vectors. -/
def Full (B : Nat → Nat) : Prop :=
  ∀ x, x < 512 → ∀ y, y < 512 →
    (∀ i, i < 3 → ∀ r, r < 3 → blockAt B x i r = blockAt B y i r) → x = y

theorem lane_injection {x y : Nat} (hx : x < 2^27) (hy : y < 2^27)
    (h : ∀ k, k < 3 → lane x k = lane y k) : x = y := by
  apply bit_bound_ext hx hy
  intro b hb
  have hk : b / 9 < 3 := by omega
  have ht : b % 9 < 9 := by omega
  have e := congrArg (fun z : Nat => z.testBit (b%9)) (h _ hk)
  simp only [lane, bit_pack ht] at e
  rwa [Nat.div_add_mod] at e

theorem symbol_injection {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    {B : Nat → Nat} (hb : Full B) (x : Nat) (hx : x < 2^27) (y : Nat) (hy : y < 2^27)
    (h : ∀ s, s < n → symbol B (ofFin u s) (ofFin v s) x =
        symbol B (ofFin u s) (ofFin v s) y) : x = y := by
  apply lane_injection hx hy
  intro k hk
  apply hb (lane x k) (bsum_lt _ 9) (lane y k) (bsum_lt _ 9)
  intro i hi r hr
  rw [← transmitted hd B x hk hi hr, ← transmitted hd B y hk hi hr]
  exact xsum_congr (fun s hs => by rw [h s hs])

end Mission53
