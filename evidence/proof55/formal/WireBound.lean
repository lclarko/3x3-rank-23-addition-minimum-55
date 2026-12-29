import Mission53.Duplicate
import Mission53.Dead

/-! A small checker for the actual one-leg price obstruction. All 9 input
coordinates are free, an XOR gate combines any two earlier wires. Only the
two coverage statements in the later module refer to the search. -/
namespace Price55
open AddLB Mission53 Mission53.RR
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def units : List Nat := (List.range 9).map fun j => 2^j

/-- Arbitrary product order and a relabeling of coordinates preserving the ordinary grid. -/
structure Frame where
  f : Nat → Nat
  inj : ∀ ⦃a b⦄, f a = f b → a = b
  xor : ∀ a b, f (a ^^^ b) = (f a ^^^ f b)
  unit : ∀ i, i < 9 → f (2^i) ∈ units
  grid : ∃ (p q : Fin 3 → Fin 3) (t : Bool), ∀ i j : Fin 3,
    f (2^(3*i.val+j.val)) =
      2^(if t then 3*(q j).val+(p i).val else 3*(p i).val+(q j).val)

def Presents (u : Leg) (w : List Nat) : Prop :=
  ∃ a : Frame, ((List.ofFn u).map a.f).Perm w

def gates (a : Frame) : SLP → List Nat
  | [] => []
  | (i,j)::P => a.f (val 9 P i ^^^ val 9 P j) :: gates a P

theorem ngates (a : Frame) (P : SLP) : (gates a P).length = P.length := by
  induction P with
  | nil => rfl
  | cons t P ih => cases t; simp [gates,ih]

theorem available (a : Frame) (P : SLP) (i : Nat) (hi : i < 9+P.length) :
    a.f (val 9 P i) ∈ units ∨ a.f (val 9 P i) ∈ gates a P := by
  induction P with
  | nil =>
    have h : i < 9 := by simpa using hi
    rw [val_input 9 [] h]
    exact Or.inl (a.unit i h)
  | cons t P ih =>
    obtain ⟨j,k⟩ := t
    simp only [List.length_cons] at hi
    by_cases last : i = 9+P.length
    · subst i
      rw [val_head, gates]
      exact Or.inr List.mem_cons_self
    · have less : i < 9+P.length := by omega
      rw [val_cons_lt _ _ _ _ less, gates]
      exact (ih less).imp_right (fun h => List.mem_cons_of_mem _ h)

theorem escape (a : Frame) (P : SLP) (ok : WF 9 P) (S : List Nat) (u : units ⊆ S)
    (fail : ¬ gates a P ⊆ S) :
    ∃ x ∈ S, ∃ y ∈ S, (x ^^^ y) ∈ gates a P ∧ (x ^^^ y) ∉ S := by
  induction P with
  | nil => exact False.elim (fail (by simp [gates]))
  | cons t P ih =>
    obtain ⟨i,j⟩ := t
    obtain ⟨hi,hj,wf⟩ := ok
    rw [gates] at fail ⊢
    by_cases before : gates a P ⊆ S
    · have hv (k : Nat) (hk : k < 9+P.length) : a.f (val 9 P k) ∈ S :=
        (available a P k hk).elim (fun h => u h) (fun h => before h)
      refine ⟨_,hv i hi,_,hv j hj,?_,?_⟩
      · rw [← a.xor]
        exact List.mem_cons_self
      · rw [← a.xor]
        intro hm
        apply fail
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact hm
        · exact before h
    · obtain ⟨x,hx,y,hy,h,h'⟩ := ih wf before
      exact ⟨x,hx,y,hy,List.mem_cons_of_mem _ h,h'⟩

/-- A barrier contains the units, omits some demanded wire, and is
closed under all XORs whose results are demanded. -/
def barrier (d s : List Nat) : Bool :=
  units.all (fun x => decide (x ∈ s)) &&
  (d.any (fun x => decide (x ∉ s)) &&
   s.all (fun x => s.all fun y => decide ((x ^^^ y) ∈ d → (x ^^^ y) ∈ s)))

theorem breach (a : Frame) (P : SLP) (ok : WF 9 P) {d s : List Nat}
    (all : d ⊆ gates a P) (cut : barrier d s = true) :
    ∃ x ∈ s, ∃ y ∈ s, (x ^^^ y) ∈ gates a P ∧ (x ^^^ y) ∉ d := by
  simp only [barrier,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at cut
  obtain ⟨free,⟨v,hd,notin⟩,closed⟩ := cut
  obtain ⟨x,hx,y,hy,h,h'⟩ := escape a P ok s (fun _ e => free _ e)
    (fun sub => notin (sub (all hd)))
  exact ⟨x,hx,y,hy,h,fun t => h' (closed x hx y hy t)⟩

def lock (d s : List Nat) (h : Nat) : Bool :=
  s.all fun x => decide ((h ^^^ x) ∈ d → (h ^^^ x) ∈ s)

theorem locked {d s : List Nat} {h : Nat} (nz : 0 ∉ d) (outside : h ∉ d)
    (b : barrier d s = true) (l : lock d s h = true) :
    barrier d (h::s) = true := by
  simp only [barrier,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at b ⊢
  simp only [lock,List.all_eq_true,decide_eq_true_eq] at l
  obtain ⟨free,⟨v,hd,miss⟩,closed⟩ := b
  refine ⟨fun x hx => List.mem_cons_of_mem _ (free x hx), ⟨v,hd,?_⟩,?_⟩
  · intro hv
    rcases List.mem_cons.mp hv with eq|mem
    · exact outside (eq ▸ hd)
    · exact miss mem
  · intro x hx y hy he
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hx with e|hxs
    · subst x
      rcases List.mem_cons.mp hy with g|hys
      · subst y
        exact False.elim (nz (by simpa using he))
      · exact l y hys he
    · rcases List.mem_cons.mp hy with g|hys
      · subst y
        rw [Nat.xor_comm] at he ⊢
        exact l x hxs he
      · exact closed x hxs y hys he

structure Row where
  words : List Nat
  demand : List Nat
  first : List Nat
  left : List Nat
  right : List Nat

def correct (w d : List Nat) : Bool :=
  decide d.Nodup && d.all (fun x => decide (x ∈ w ∧ x ∉ units ∧ x ≠ 0))

theorem bound_demand {w d : List Nat} (hd : correct w d = true)
    (a : Frame) (u : Leg) (ha : ((List.ofFn u).map a.f).Perm w)
    (P : SLP) (hp : Computes 9 P (fun x => ∃ i, u i = x)) :
    d.Nodup ∧ d ⊆ gates a P ∧ 0 ∉ d := by
  simp only [correct,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hd
  refine ⟨hd.1,?_,fun h => (hd.2 0 h).2.2 rfl⟩
  intro x hx
  obtain ⟨h,notunit,_⟩ := hd.2 x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (ha.mem_iff.mpr h)
  obtain ⟨i,lt,eq⟩ := hp.2 z (List.mem_ofFn.mp hz)
  subst z
  exact (available a P i lt).resolve_left notunit

def costCheck (r : Row) : Bool :=
  let d := r.demand
  (decide (13 ≤ d.length)) ||
  (barrier d r.first &&
   (decide (12 ≤ d.length) ||
    (decide (11 ≤ d.length) && barrier d r.left && barrier d r.right &&
     r.first.all (fun x => r.first.all fun y =>
       decide ((x ^^^ y) ∈ d) || lock d r.first (x ^^^ y) || lock d r.left (x ^^^ y) || lock d r.right (x ^^^ y)))))

theorem price {r : Row} (good : correct r.words r.demand = true)
    (cost : costCheck r = true) {u : Leg} (showing : Presents u r.words)
    (P : SLP) (hp : Computes 9 P (fun x => ∃ i, u i = x)) : 13 ≤ P.length := by
  obtain ⟨a,ha⟩ := showing
  obtain ⟨nd,sub,nz⟩ := bound_demand good a u ha P hp
  rw [← ngates a P]
  simp only [costCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cost
  rcases cost with enough|⟨b,next⟩
  · exact Nat.le_trans enough (nd.length_le_of_subset sub)
  obtain ⟨x,hx,y,hy,h,absent⟩ := breach a P hp.1 sub b
  have more := List.nodup_cons.mpr ⟨absent,nd⟩
  have plus : (x ^^^ y)::r.demand ⊆ gates a P := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact sub hz
  rcases next with enough|⟨⟨⟨few,left⟩,right⟩,pair⟩
  · have := more.length_le_of_subset plus
    simp only [List.length_cons] at this
    omega
  have cut : ∃ s, barrier r.demand ((x ^^^ y)::s) = true := by
    rcases pair x hx y hy with (((bad|h0)|hl)|hr)
    · exact False.elim (absent bad)
    · exact ⟨_,locked nz absent b h0⟩
    · exact ⟨_,locked nz absent left hl⟩
    · exact ⟨_,locked nz absent right hr⟩
  obtain ⟨s,cut⟩ := cut
  -- The new escape must differ from the old one. Keep its stronger conclusion.
  simp only [barrier,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at cut
  obtain ⟨free,⟨v,hd,miss⟩,closed⟩ := cut
  obtain ⟨q,hq,t,ht,hnew,notin⟩ := escape a P hp.1 ((x ^^^ y)::s)
    (fun _ e => free _ e) (fun incl => miss (incl (sub hd)))
  have outside : (q ^^^ t) ∉ (x ^^^ y)::r.demand := by
    intro hab
    rcases List.mem_cons.mp hab with eq|mem
    · exact notin (by rw [eq]; exact List.mem_cons_self)
    · exact notin (closed q hq t ht mem)
  have := (List.nodup_cons.mpr ⟨outside,more⟩).length_le_of_subset
    (show (q ^^^ t)::(x ^^^ y)::r.demand ⊆ gates a P from by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hnew
      · exact plus hz)
  simp only [List.length_cons] at this
  omega

end Price55
