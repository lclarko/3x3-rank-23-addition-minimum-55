module
public import Mission53.QScalarNecessary
@[expose] public section
namespace Mission53.RR.Q321
open AddLB Four

structure Test where
  probe : Probe
  kernels : List Nat

def Test.good (t : Test) (x : Nat) (L : List Nat) : Bool :=
  t.probe.good && decide (t.probe.q < 512) &&
    [1,10,160,306].all (fun y => dot t.probe.q y == false) && dot t.probe.q x &&
    (((L.filter (dot t.probe.q)).length == t.probe.h) ||
      ((L.filter (dot t.probe.q)).length == t.probe.h+1)) &&
    t.kernels.all (fun k => decide (k < 512) && (mul t.probe.q k == 0))

private theorem Test.sound (t : Test) (x : Nat) (L : List Nat) (h : t.good x L = true) :
    t.probe.good = true ∧ t.probe.q < 512 ∧
    (∀ y ∈ [1,10,160,306], dot t.probe.q y = false) ∧ dot t.probe.q x = true ∧
    ((L.filter (dot t.probe.q)).length = t.probe.h ∨ (L.filter (dot t.probe.q)).length = t.probe.h+1) ∧
    ∀ k ∈ t.kernels, k < 512 ∧ mul t.probe.q k = 0 := by
  simpa only [Test.good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    beq_iff_eq,and_assoc] using h

def imageBool (T : Probe) (Z : Nat) : Bool := mul T.q (mul T.back Z) == Z

def Test.gens (t : Test) (L : List Nat) (Z : Nat) : List Nat :=
  if (L.filter (dot t.probe.q)).length == t.probe.h then
    (mul t.probe.back Z ^^^ 512) :: t.kernels
  else if imageBool t.probe Z then [] else t.kernels

structure ScalarCase where
  words : List Nat
  marked : Nat
  tests : List Test
  coeff : List Nat

def ScalarCase.gens (c : ScalarCase) (Z : Nat) : List Nat := c.tests.flatMap (fun t => t.gens c.words Z)
def ScalarCase.images (c : ScalarCase) (Z : Nat) : Bool :=
  c.tests.all (fun t => if (c.words.filter (dot t.probe.q)).length == t.probe.h then imageBool t.probe Z else true)
def ScalarCase.good (c : ScalarCase) : Bool :=
  c.words.contains c.marked && c.tests.all (fun t => t.good c.marked c.words) &&
    (List.range 512).all (fun Z => !(c.images Z) ||
      (combine (fun i => (c.gens Z).getD i 0) (c.coeff.getD Z 0) (c.gens Z).length == 512))

private theorem dot512 (v : Nat) : dot v 512 = false := by
  have hz : ∀ i : Fin 9, (512 : Nat).testBit i.val = false := by decide +kernel
  unfold dot
  have he : ∀ i, i < 9 → (v.testBit i && (512 : Nat).testBit i) = false := by
    intro i hi
    rw [hz ⟨i,hi⟩, Bool.and_false]
  rw [xsum_congr he]
  exact parity_false 9

private theorem dot_combine (v : Nat) (B : Nat → Nat) (a k : Nat) :
    dot v (combine B a k) = xsum (fun i => a.testBit i && dot v (B i)) k := by
  induction k with
  | zero => exact dot_zero_right v
  | succ k ih =>
    rw [combine,dot_xor_right,ih,xsum]
    cases a.testBit k <;> simp [dot_zero_right]

private theorem Test.gen_sound (t : Test) (x : Nat) (L : List Nat) (v Z : Nat)
    (good : t.good x L = true) (nec : t.probe.Necessary L v Z) :
    ∀ g ∈ t.gens L Z, dot v g = g.testBit 9 := by
  have h := Test.sound t x L good
  have kernel (k : Nat) (hk : k ∈ t.kernels) (kill : t.probe.Kill v) :
      dot v k = k.testBit 9 := by
    have small := h.2.2.2.2.2 k hk
    rw [dot_comm,kill k small.1 small.2,Nat.testBit_lt_two_pow small.1]
  by_cases tight : (L.filter (dot t.probe.q)).length = t.probe.h
  · have ht := nec.1 tight
    intro g hg
    simp only [Test.gens,tight,beq_self_eq_true,↓reduceIte] at hg
    rcases List.mem_cons.mp hg with he | hk
    · rw [he,dot_xor_right,dot_comm v (mul t.probe.back Z),ht.2.2,dot512,
        Nat.testBit_xor,Nat.testBit_lt_two_pow (mul_bound _ _)]
      rfl
    · exact kernel g hk ht.2.1
  · have spare : (L.filter (dot t.probe.q)).length = t.probe.h+1 := h.2.2.2.2.1.resolve_left tight
    by_cases image : imageBool t.probe Z = true
    · intro g hg
      simp only [Test.gens,tight,beq_iff_eq,↓reduceIte,image,List.not_mem_nil] at hg
    · have ni : ¬ t.probe.Image Z := by simpa only [imageBool,Probe.Image,beq_iff_eq] using image
      have kill := (nec.2 spare).resolve_left ni
      intro g hg
      have hk : g ∈ t.kernels := by simpa only [Test.gens,tight,beq_iff_eq,↓reduceIte,image,Bool.false_eq_true,ite_false] using hg
      exact kernel g hk kill

/-- A finite tagged-vector relation eliminates the unknown companion form.
    Every generator's low-nine-bit evaluation equals its tenth bit, whereas
    the checked XOR combination is precisely the isolated tenth bit 512. -/
theorem ScalarCase.reject (c : ScalarCase) (good : c.good = true) : ¬ ScalarOK c.words := by
  intro scalar
  have h := (Bool.and_eq_true _ _).mp good
  have hp := (Bool.and_eq_true _ _).mp h.1
  have member : c.marked ∈ c.words := List.contains_iff_mem.mp hp.1
  obtain ⟨v,Z,hv,hZ,nec⟩ := scalar c.marked member
  have valid (t : Test) (ht : t ∈ c.tests) : t.good c.marked c.words = true := List.all_eq_true.mp hp.2 t ht
  have necessary (t : Test) (ht : t ∈ c.tests) : t.probe.Necessary c.words v Z := by
    have sound := Test.sound t c.marked c.words (valid t ht)
    exact nec t.probe sound.1 sound.2.1 sound.2.2.1 sound.2.2.2.1
  have images : c.images Z = true := by
    apply List.all_eq_true.mpr
    intro t ht
    by_cases tight : (c.words.filter (dot t.probe.q)).length = t.probe.h
    · have im := ((necessary t ht).1 tight).1
      simpa only [ScalarCase.images,imageBool,Probe.Image,tight,beq_self_eq_true,↓reduceIte,beq_iff_eq] using im
    · simp only [tight,beq_iff_eq,↓reduceIte]
  have checked := List.all_eq_true.mp h.2 Z (List.mem_range.mpr hZ)
  have relation : combine (fun i => (c.gens Z).getD i 0) (c.coeff.getD Z 0) (c.gens Z).length = 512 := by
    simpa only [images,Bool.not_true,Bool.false_or,beq_iff_eq] using checked
  have readings : ∀ g ∈ c.gens Z, dot v g = g.testBit 9 := by
    intro g hg
    obtain ⟨t,ht,hg⟩ := List.mem_flatMap.mp hg
    exact Test.gen_sound t c.marked c.words v Z (valid t ht) (necessary t ht) g hg
  have same : dot v (combine (fun i => (c.gens Z).getD i 0) (c.coeff.getD Z 0) (c.gens Z).length) =
      (combine (fun i => (c.gens Z).getD i 0) (c.coeff.getD Z 0) (c.gens Z).length).testBit 9 := by
    rw [dot_combine,combine_bit]
    apply xsum_congr
    intro i hi
    have mem : (c.gens Z).getD i 0 ∈ c.gens Z := by
      simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD]
      exact List.getElem_mem hi
    rw [readings _ mem]
  rw [relation,dot512] at same
  exact Bool.false_ne_true same

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.ScalarCase.reject
