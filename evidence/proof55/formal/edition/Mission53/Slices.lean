module
public import Mission53.Projection
public import Mission53.Block
/-!
A local necessary test. The auxiliary pairs on all *other* positions may be
selected independently for every functional and every slot under test. No
hypothesis of a common completion is built into the census predicate.
-/
@[expose] public section
namespace Mission53
open AddLB

/-- H[i,j] in direct orientation, for the two companions of the first leg. -/
def moment (v w i j : Nat) : Bool :=
  xsum (fun k => v.testBit (3*j+k) && w.testBit (3*k+i)) 3

def FirstMoment (u v w : Leg) : Prop :=
  ∀ a i j, a < 9 → i < 3 → j < 3 →
    xsum (fun s => (ofFin u s).testBit a && moment (ofFin v s) (ofFin w s) i j) 23 =
      decide (a = 3*i+j)

theorem first_moment {u v w : Leg} (hd : IsDecomp u v w) : FirstMoment u v w := by
  intro a i j ha hi hj
  simp only [moment, left_parity]
  rw [parity_swap 23 3]
  have replace : ∀ k, k < 3 →
      xsum (fun s => (ofFin u s).testBit a &&
        ((ofFin v s).testBit (3*j+k) && (ofFin w s).testBit (3*k+i))) 23 =
      decide (a = 3*i+j) := by
    intro k hk
    simp only [← Bool.and_assoc]
    rw [hd.2 a _ _ ha (by omega) (by omega), coord_cyclic ha hi hj hk hk]
    simp
  rw [xsum_congr replace]
  cases decide (a = 3*i+j) <;> rfl

/-- Slots are fixed one at a time. Their companions must admit the 81-bit
first-moment identity jointly. Each scalar test has its own remaining pairs. -/
def SliceTest (u : Leg) : Prop :=
  ∃ v w : Leg, LowMasks u v w ∧ FirstMoment u v w ∧
    ∀ y, y < 512 → ∀ i : Fin 23,
      ∃ a b : Leg, a i = v i ∧ b i = w i ∧ LowMasks u a b ∧ WitnessesSlice u a b y

theorem passes_slices {u v w : Leg} (hd : IsDecomp u v w) : SliceTest u :=
  ⟨v,w,hd.1,first_moment hd,fun y _ _i => ⟨v,w,rfl,rfl,hd.1,slice_eq hd y⟩⟩

end Mission53
#print axioms Mission53.passes_slices
