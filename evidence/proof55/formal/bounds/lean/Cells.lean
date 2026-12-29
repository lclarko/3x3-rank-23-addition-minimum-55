/- Restriction and output definitions adapted to Boolean matrices for this paper
   from I. Rudich and L.-M. Rousseau, Zenodo 23047901 (Apache-2.0). See bounds/LICENSE. -/
import Program
import Mission53.TableInput
/- 3 by 3 binary matrices represented as functions on two Fin 3 indices.
   In the source restriction conditions are multiplied entry by entry,
   with the outputs of program_output in ordinary row and column order. -/
namespace Cited
open Mission53 Mission53.RR AddLB
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def mask_matrix (m : Nat) : Bit := fun i j => m.testBit (3*i.val + j.val)
def entry (M : Bit) (t : Nat) := M ⟨(t/3)%3,Nat.mod_lt _ (by decide)⟩ ⟨t%3,Nat.mod_lt _ (by decide)⟩
def code (M : Bit) := bsum (entry M) 9
def cast (M : Wt) : Bit := fun i k => reduceInt (M i k)
def lift (X : Bit) : Wt := fun i k => if X i k then 1 else 0
def transpose (X : Bit) : Bit := fun i k => X k i

def productBit (A B : Bit) : Bit := fun i k =>
  (A i 0 && B 0 k) ^^ ((A i 1 && B 1 k) ^^ (A i 2 && B 2 k))

def pairing (X A : Bit) := all_cells.foldr (fun p b => (X p.1 p.2 && A p.1 p.2) ^^ b) false
def MeetsCondition (A X : Bit) := pairing X A = false
def IsValidTableDecomposition (conditions : List Bit) (L : Decomposition) : Prop :=
  ∀ A B : Bit, (∀ X ∈ conditions, MeetsCondition A X) →
    program_output (decomposition_to_program L) A B = productBit A B

def SourceBound (conditions : List Bit) (n : Nat) : Prop :=
  ∀ L : Decomposition, IsValidTableDecomposition conditions L → n ≤ L.length

theorem decode (X : Bit) : mask_matrix (code X) = X := by
  funext i j
  rw [mask_matrix,code,bit_pack (show 3*i.val+j.val < 9 by omega)]
  have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl

theorem small (X : Bit) : code X < 512 := bsum_lt _ _
theorem encode {x : Nat} (lt : x < 512) : code (mask_matrix x) = x := by
  apply bit_bound_ext (n:=9) (small _) lt
  intro i hi
  rw [code,bit_pack hi,entry,mask_matrix]
  dsimp only
  rw [show 3 * (i / 3 % 3) + i % 3 = i by omega]

theorem lift_cast (X : Bit) : cast (lift X) = X := by
  funext i k
  unfold cast lift
  cases X i k <;> rfl

theorem reverse_twice (X : Bit) : transpose (transpose X) = X := rfl

theorem multiply (x y : Nat) (i k : Pos) :
    productBit (mask_matrix x) (mask_matrix y) i k = tableProduct x y i.val k.val := by
  simp only [productBit,mask_matrix,tableProduct,xsum,Bool.false_xor,Bool.xor_assoc]
  rfl

theorem all_nine : all_cells =
    [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)] := by decide

theorem masks (x a : Nat) :
    pairing (mask_matrix a) (mask_matrix x) = dot x a := by
  rw [pairing,all_nine]
  simp only [List.foldr_cons,List.foldr_nil,mask_matrix,dot,xsum,Bool.false_xor,
    Bool.xor_false,Bool.xor_assoc]
  simp only [Bool.and_comm]
  rfl

theorem linear (x : Nat) (M : Wt) : lin M (mask_matrix x) = dot x (code (cast M)) := by
  rw [← masks,decode]
  rfl

theorem admissible (S : List Nat) (x : Nat) :
    (∀ X ∈ S.map mask_matrix, MeetsCondition (mask_matrix x) X) ↔
    ∀ a ∈ S, dot x a = false := by
  simp only [List.forall_mem_map,MeetsCondition,masks]

abbrev Label := Nat × Nat × Nat
def labels (p : Triple) : Label :=
  (code (cast p.1), code (cast p.2.1), code (transpose (cast p.2.2)))
def triple (q : Label) : Triple :=
  (lift (mask_matrix q.1),lift (mask_matrix q.2.1),lift (transpose (mask_matrix q.2.2)))
def scalar (x y i k : Nat) (q : Label) : Bool :=
  dot x q.1 && dot y q.2.1 && q.2.2.testBit (3*k+i)

theorem from_labels (p : Label) (a : p.1 < 512) (b : p.2.1 < 512) (c : p.2.2 < 512) :
    labels (triple p) = p := by
  simp only [labels,triple,lift_cast,reverse_twice,encode a,encode b,encode c]

theorem direct (x y : Nat) (i k : Pos) (z : Triple) :
    (reduceInt (z.2.2 i k) && mult (mask_matrix x) (mask_matrix y) z) =
      scalar x y i.val k.val (labels z) := by
  have e : (code (transpose (cast z.2.2))).testBit (3*k.val+i.val) = reduceInt (z.2.2 i k) := by
    change mask_matrix (code (transpose (cast z.2.2))) k i = _
    rw [decode];rfl
  simp only [mult,linear,scalar,labels,e]
  exact Bool.and_comm _ _

end Cited
