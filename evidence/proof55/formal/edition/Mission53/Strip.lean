module
public import Mission53.Row
@[expose] public section
namespace Mission53
open AddLB
namespace StripProof

def matrix (m : Nat) : Mat := fun i j => m.testBit (3*i+j)
def axis : List Nat := [0,4,32,36,256,260,288,292]
def tops : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 64, 65, 66, 67, 72, 73, 74, 75, 80, 81, 82, 83, 88, 89, 90, 91, 128, 129, 130, 131, 136, 137, 138, 139, 144, 145, 146, 147, 152, 153, 154, 155, 192, 193, 194, 195, 200, 201, 202, 203, 208, 209, 210, 211, 216, 217, 218, 219]
def code (x : Nat) : Nat := (x &&& 3) + 4*((x/8) &&& 3) + 16*((x/64) &&& 3)
def axisCode (x : Nat) : Nat := (if x.testBit 2 then 1 else 0) +
  (if x.testBit 5 then 2 else 0) + (if x.testBit 8 then 4 else 0)
def entries : List (Nat × Nat × Nat × Nat × Nat) := [
  (84,84,84,84,0),
  (140,98,161,161,1),
  (84,84,161,161,1),
  (204,114,161,161,1),
  (140,98,98,140,1),
  (140,98,225,169,1),
  (84,84,266,266,2),
  (84,84,282,267,2),
  (84,84,98,140,1),
  (84,84,273,273,2),
  (84,84,225,169,1),
  (84,84,275,275,2),
  (204,114,98,140,1),
  (84,84,281,281,2),
  (84,84,267,282,2),
  (204,114,225,169,1),
  (140,98,84,84,1),
  (140,98,169,225,1),
  (84,84,140,98,2),
  (84,84,172,99,2),
  (140,98,114,204,1),
  (140,98,233,233,1),
  (84,84,394,330,2),
  (84,84,410,331,2),
  (84,84,84,84,2),
  (84,84,337,337,2),
  (84,84,204,114,2),
  (84,84,467,339,2),
  (84,84,116,92,2),
  (84,84,345,345,2),
  (84,84,459,346,2),
  (84,84,236,123,2),
  (84,84,84,84,1),
  (84,84,161,161,2),
  (84,84,169,225,1),
  (84,84,165,163,2),
  (84,84,98,140,2),
  (84,84,225,169,2),
  (84,84,330,394,2),
  (84,84,474,395,2),
  (84,84,114,204,1),
  (84,84,401,401,2),
  (84,84,233,233,1),
  (84,84,403,403,2),
  (84,84,102,156,2),
  (84,84,473,409,2),
  (84,84,331,410,2),
  (84,84,229,187,2),
  (204,114,84,84,1),
  (84,84,169,225,2),
  (84,84,141,226,2),
  (204,114,169,225,1),
  (84,84,114,204,2),
  (84,84,233,233,2),
  (84,84,458,458,2),
  (84,84,346,459,2),
  (84,84,86,212,2),
  (84,84,465,465,2),
  (84,84,205,242,2),
  (84,84,339,467,2),
  (204,114,114,204,1),
  (84,84,409,473,2),
  (84,84,395,474,2),
  (204,114,233,233,1)
]

def entry (k : Nat) := entries.getD k (273,273,273,273,0)
def basis (kind : Nat) : List Nat := if kind = 0 then [1,2,4] else if kind = 1 then [1,2,4,8] else [1,2,4,80]
def lower (kind : Nat) : Nat := if kind = 0 then 15 else 14

def action (k x : Nat) : Nat :=
  rowChange (matrix (entry k).1) (reflect (rowChange (matrix (entry k).2.2.1) x))

def word (k m : Nat) : Nat :=
  axis.getD (m%8) 0 ^^^ (if m < 8 then 0 else tops.getD k 0)

theorem checked_inv : ∀ k : Fin 64, ∀ i j : Fin 3,
    (xsum (fun a => matrix (entry k.val).1 i.val a && matrix (entry k.val).2.1 a j.val) 3 = decide (i.val = j.val)) ∧
    (xsum (fun a => matrix (entry k.val).2.1 i.val a && matrix (entry k.val).1 a j.val) 3 = decide (i.val = j.val)) ∧
    (xsum (fun a => matrix (entry k.val).2.2.1 i.val a && matrix (entry k.val).2.2.2.1 a j.val) 3 = decide (i.val = j.val)) ∧
    (xsum (fun a => matrix (entry k.val).2.2.2.1 i.val a && matrix (entry k.val).2.2.1 a j.val) 3 = decide (i.val = j.val)) := by decide +kernel

theorem checked_images : ∀ k : Fin 64, ∀ m : Fin 16,
    action k.val (word k.val m.val) ∈ spanWords (basis (entry k.val).2.2.2.2) := by decide +kernel

theorem checked_code : ∀ a : Fin 512, code a.val < 64 ∧
    tops.getD (code a.val) 0 = topPart a.val ∧
    ((entry (code a.val)).2.2.2.2 = 0 ↔ topPart a.val = 0) := by decide +kernel

theorem checked_axis : ∀ x : Fin 512, axisCode x.val < 8 ∧
    axis.getD (axisCode x.val) 0 ^^^ topPart x.val = x.val := by decide +kernel

theorem action_frame (k : Nat) (hk : k < 64) (u : Leg) :
    Reframe u (fun t => action k (u t)) := by
  have h1 : PairInv (matrix (entry k).1) (matrix (entry k).2.1) :=
    fun i hi j hj => (checked_inv ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).1
  have h2 : PairInv (matrix (entry k).2.1) (matrix (entry k).1) :=
    fun i hi j hj => (checked_inv ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).2.1
  have h3 : PairInv (matrix (entry k).2.2.1) (matrix (entry k).2.2.2.1) :=
    fun i hi j hj => (checked_inv ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).2.2.1
  have h4 : PairInv (matrix (entry k).2.2.2.1) (matrix (entry k).2.2.1) :=
    fun i hi j hj => (checked_inv ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).2.2.2
  exact Reframe.trans (Reframe.step u _ _ h3 h4)
    (Reframe.trans (Reframe.transpose _) (Reframe.step _ _ _ h1 h2))

theorem strip_word {a x : Nat} (ha : a < 512) (hx : x ∈ strip a) :
    ∃ m : Fin 16, word (code a) m.val = x := by
  obtain ⟨hxb,he⟩ := (mem_strip x a).mp hx
  obtain ⟨hc,hs⟩ := checked_axis ⟨x,hxb⟩
  change axisCode x < 8 at hc
  change axis.getD (axisCode x) 0 ^^^ topPart x = x at hs
  obtain ⟨_,hcodel,_⟩ := checked_code ⟨a,ha⟩
  rcases he with he | he
  · refine ⟨⟨axisCode x, by omega⟩, ?_⟩
    simp only [word, Nat.mod_eq_of_lt hc, ite_eq_left hc]
    simpa only [he] using hs
  · refine ⟨⟨8+axisCode x, by omega⟩, ?_⟩
    have hm : (8+axisCode x)%8 = axisCode x := by omega
    have hn : ¬ 8+axisCode x < 8 := by omega
    simp only [word, hm, ite_eq_right hn, hcodel]
    simpa only [he] using hs

theorem transported_occupancy (w : Leg) (a : Nat) (ha : a < 512) :
    occupancy (strip a) w ≤ occupancy (spanWords (basis (entry (code a)).2.2.2.2))
      (fun t => action (code a) (w t)) := by
  unfold occupancy
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro t ht
  obtain ⟨_,hm⟩ := List.mem_filter.mp ht
  obtain ⟨m,he⟩ := strip_word ha (of_decide_eq_true hm)
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
  change action (code a) (w t) ∈ spanWords (basis (entry (code a)).2.2.2.2)
  rw [← he]
  exact checked_images ⟨code a,(checked_code ⟨a,ha⟩).1⟩ m

end StripProof
end Mission53
