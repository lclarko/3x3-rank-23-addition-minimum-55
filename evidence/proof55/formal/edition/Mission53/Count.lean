module
public import Init

@[expose] public section
namespace Mission53

/-- Product of the listed coordinate-image cardinalities. Duplicate entries are
    permitted, so this is an upper bound when the lists repeat values. -/
def imageProduct (S : Nat → List Nat) : Nat → Nat
  | 0 => 1
  | n+1 => imageProduct S n * (S n).length

private theorem map_nodup_on {α β : Type} {xs : List α} (g : α → β)
    (hn : xs.Nodup)
    (hi : ∀ x, x ∈ xs → ∀ y, y ∈ xs → g x = g y → x = y) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have hba : b = a := hi b (List.mem_cons_of_mem a hb) a
        List.mem_cons_self he
      exact ha (hba ▸ hb)
    · exact ih ht (fun x hx y hy he =>
        hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) he)

/-- An injectively indexed family contained in a list cannot exceed its length. -/
private theorem count_in_list {α : Type} {n : Nat} (L : List α) (f : Nat → α)
    (hb : ∀ x, x < n → f x ∈ L)
    (hi : ∀ x, x < n → ∀ y, y < n → f x = f y → x = y) : n ≤ L.length := by
  have hn : ((List.range n).map f).Nodup :=
    map_nodup_on f List.nodup_range
      (fun x hx y hy he => hi x (List.mem_range.mp hx) y (List.mem_range.mp hy) he)
  have hs : (List.range n).map f ⊆ L := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hb x (List.mem_range.mp hx)
  simpa using hn.length_le_of_subset hs

/-- The elementary finite pigeonhole bound for an injection of initial intervals. -/
theorem count_injection {n m : Nat} (f : Nat → Nat)
    (hb : ∀ x, x < n → f x < m)
    (hi : ∀ x, x < n → ∀ y, y < n → f x = f y → x = y) : n ≤ m := by
  have h := count_in_list (List.range m) f
    (fun x hx => List.mem_range.mpr (hb x hx)) hi
  simpa using h

/-- A finite coordinate word, stored with its last coordinate first. -/
private def word (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => f k :: word f k

/-- All choices of the first k coordinates from their listed images. -/
private def choices (S : Nat → List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (choices S k).flatMap (fun w => (S k).map (fun a => a :: w))

private theorem extend_length (L : List (List Nat)) (A : List Nat) :
    (L.flatMap (fun w => A.map (fun a => a :: w))).length = L.length * A.length := by
  induction L with
  | nil => simp
  | cons w L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem choices_length (S : Nat → List Nat) (k : Nat) :
    (choices S k).length = imageProduct S k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [choices, extend_length, ih, imageProduct]

private theorem word_mem_choices (S : Nat → List Nat) (f : Nat → Nat) (k : Nat)
    (hs : ∀ i, i < k → f i ∈ S i) : word f k ∈ choices S k := by
  induction k with
  | zero => simp [word, choices]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨word f k, ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)), ?_⟩
    exact List.mem_map.mpr ⟨f k, hs k (Nat.lt_succ_self k), rfl⟩

private theorem values_eq_of_word_eq (f g : Nat → Nat) (k : Nat)
    (he : word f k = word g k) : ∀ i, i < k → f i = g i := by
  induction k with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    have hc := List.cons.inj he
    intro i hi
    by_cases hik : i < k
    · exact ih hc.2 i hik
    · have hik : i = k := by omega
      exact hik ▸ hc.1

/-- Distinct rows with coordinate i drawn from S i are at most the product of
    those listed coordinate-image sizes. This requires neither nonempty nor
    duplicate-free image lists, and includes the zero-coordinate case. -/
theorem bounded_maps {N k : Nat} (S : Nat → List Nat) (f : Nat → Nat → Nat)
    (hs : ∀ x, x < N → ∀ i, i < k → f x i ∈ S i)
    (hi : ∀ x, x < N → ∀ y, y < N → (∀ i, i < k → f x i = f y i) → x = y) :
    N ≤ imageProduct S k := by
  have h := count_in_list (choices S k) (fun x => word (f x) k)
    (fun x hx => word_mem_choices S (f x) k (hs x hx))
    (fun x hx y hy he => hi x hx y hy (values_eq_of_word_eq (f x) (f y) k he))
  simpa only [choices_length] using h

end Mission53

#print axioms Mission53.count_injection
#print axioms Mission53.bounded_maps
