module
public import Mission53.QScalarCore
@[expose] public section
namespace Mission53.RR.Q321
open AddLB Four

structure Probe where
  q : Nat
  h : Nat
  embed : Nat
  decode : Nat
  back : Nat
  deriving BEq

def Probe.good (T : Probe) : Bool :=
  decide (T.h ≤ 9) &&
    (List.range (2^T.h)).all (fun a => mul T.decode (mul T.q (mul T.embed a)) == a) &&
    (List.range 512).all (fun b => mul T.q (mul T.back (mul T.q b)) == mul T.q b)

def Probe.Image (T : Probe) (Z : Nat) : Prop := mul T.q (mul T.back Z) = Z

def Probe.Kill (T : Probe) (v : Nat) : Prop :=
  ∀ k, k < 512 → mul T.q k = 0 → dot k v = false

def Probe.Necessary (T : Probe) (L : List Nat) (v Z : Nat) : Prop :=
  (((L.filter (dot T.q)).length = T.h) →
    T.Image Z ∧ T.Kill v ∧ dot (mul T.back Z) v = true) ∧
  (((L.filter (dot T.q)).length = T.h+1) → T.Image Z ∨ T.Kill v)

def ScalarOK (L : List Nat) : Prop :=
  ∀ x ∈ L, ∃ v Z : Nat, v < 512 ∧ Z < 512 ∧
    ∀ T : Probe, T.good = true → T.q < 512 →
      (∀ y ∈ [1,10,160,306], dot T.q y = false) → dot T.q x = true → T.Necessary L v Z

private theorem section_inj (T : Probe) (good : T.good = true) :
    ∀ a, a < 2^T.h → ∀ b, b < 2^T.h →
      mul T.q (mul T.embed a) = mul T.q (mul T.embed b) → a = b := by
  have checks := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp good).1).2
  have inv := fun a ha => beq_iff_eq.mp (List.all_eq_true.mp checks a (List.mem_range.mpr ha))
  intro a ha b hb he
  exact (inv a ha).symm.trans ((congrArg (mul T.decode) he).trans (inv b hb))

private theorem image_of_preimage (T : Probe) (good : T.good = true) {Z x : Nat}
    (hx : x < 512) (he : mul T.q x = Z) : T.Image Z := by
  have checks := (Bool.and_eq_true _ _).mp good |>.2
  have h := beq_iff_eq.mp (List.all_eq_true.mp checks x (List.mem_range.mpr hx))
  simpa only [Probe.Image,he] using h

private theorem tight_preimage {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (T : Probe) (good : T.good = true) {p : Nat} (hp : p ∈ hits u T.q)
    (hh : (hits u T.q).length = T.h) :
    ∃ x, x < 512 ∧ mul T.q x = reflect (ofFin w p) ∧ dot x (ofFin v p) = true := by
  have sm : ((hits u T.q).erase p).length < T.h := by
    have pos := List.length_pos_of_mem hp
    rw [List.length_erase_of_mem hp,hh]
    omega
  obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ (mul T.embed) sm
  have drop := dropped hd hp (mul T.embed a ^^^ mul T.embed b) eq
  cases bit : dot (mul T.embed a ^^^ mul T.embed b) (ofFin v p) with
  | false =>
    rw [bit,ite_eq_right (by decide : ¬ false = true),mul_add] at drop
    exact False.elim (ne (section_inj T good a ha b hb (eq_xor drop)))
  | true =>
    rw [bit,ite_eq_left rfl] at drop
    exact ⟨_,Nat.xor_lt_two_pow (n:=9) (mul_bound _ _) (mul_bound _ _),drop,bit⟩

private theorem tight_silent {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (T : Probe) (good : T.good = true) {p : Nat} (hp : p ∈ hits u T.q)
    (hh : (hits u T.q).length = T.h) {k : Nat} (hk : mul T.q k = 0) :
    dot k (ofFin v p) = false := by
  cases bit : dot k (ofFin v p) with
  | false => rfl
  | true =>
    let f (a : Nat) := if dot (mul T.embed a) (ofFin v p) then mul T.embed a ^^^ k else mul T.embed a
    have pass (a : Nat) : mul T.q (f a) = mul T.q (mul T.embed a) := by
      unfold f; split
      · rw [mul_add,hk,Nat.xor_zero]
      · rfl
    have off (a : Nat) : dot (f a) (ofFin v p) = false := by
      unfold f
      cases ha : dot (mul T.embed a) (ofFin v p) <;> simp [read_add,ha,bit]
    have sm : ((hits u T.q).erase p).length < T.h := by
      have pos := List.length_pos_of_mem hp
      rw [List.length_erase_of_mem hp,hh]; omega
    obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ f sm
    have drop := dropped hd hp _ eq
    rw [read_add,off,off,mul_add,pass,pass] at drop
    exact False.elim (ne (section_inj T good a ha b hb (eq_xor drop)))

private theorem one_spare_image {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w)
    (T : Probe) (good : T.good = true) {p : Nat} (hp : p ∈ hits u T.q)
    (hh : (hits u T.q).length = T.h+1) {k : Nat} (small : k < 512)
    (hk : mul T.q k = 0) (on : dot k (ofFin v p) = true) :
    ∃ x, x < 512 ∧ mul T.q x = reflect (ofFin w p) := by
  let base := 2^T.h
  let f (a : Nat) := if a < base then mul T.embed (a%base) else mul T.embed (a%base) ^^^ k
  have pass (a : Nat) : mul T.q (f a) = mul T.q (mul T.embed (a%base)) := by
    unfold f; split
    · rfl
    · rw [mul_add,hk,Nat.xor_zero]
  have bound (a : Nat) : f a < 512 := by
    unfold f; split
    · exact mul_bound _ _
    · exact Nat.xor_lt_two_pow (n:=9) (mul_bound _ _) small
  have sm : ((hits u T.q).erase p).length < T.h+1 := by
    have pos := List.length_pos_of_mem hp
    rw [List.length_erase_of_mem hp,hh]; omega
  obtain ⟨a,ha,b,hb,ne,eq⟩ := duplicate_response v _ f sm
  have drop := dropped hd hp _ eq
  cases bit : dot (f a ^^^ f b) (ofFin v p) with
  | true =>
    rw [bit,ite_eq_left rfl] at drop
    exact ⟨_,Nat.xor_lt_two_pow (n:=9) (bound a) (bound b),drop⟩
  | false =>
    rw [bit,ite_eq_right (by decide : ¬ false = true),mul_add,pass,pass] at drop
    have he := section_inj T good (a%base) (Nat.mod_lt _ (Nat.two_pow_pos _))
      (b%base) (Nat.mod_lt _ (Nat.two_pow_pos _)) (eq_xor drop)
    have va (c : Nat) (hc : c < 2^ (T.h+1)) : c = c%base + (if c < base then 0 else base) := by
      have lim : c < base*2 := by simpa only [base,Nat.pow_succ] using hc
      by_cases lt : c < base
      · simp [lt,Nat.mod_eq_of_lt lt]
      · have hi : c-base < base := by omega
        rw [Nat.mod_eq_sub_mod (by omega : base ≤ c),Nat.mod_eq_of_lt hi,ite_eq_right lt]
        omega
    rw [read_add] at bit
    unfold f at bit
    by_cases aa : a < base
    · by_cases bb : b < base
      · have v1 := va a ha; have v2 := va b hb; simp only [aa,bb,ite_true] at v1 v2; omega
      · simp [aa,bb,he,read_add,on] at bit
    · by_cases bb : b < base
      · simp [aa,bb,he,read_add,on] at bit
      · have v1 := va a ha; have v2 := va b hb; simp only [aa,bb,ite_false] at v1 v2; omega

/-- Every actual identity supplies the marked companion and output satisfying
    the analytic tight/one-spare necessary conditions. -/
theorem scalar_ok {n : Nat} {u v w : Fin n → Nat} (hd : IsDecomp u v w) {L : List Nat}
    (hit : ∀ q, q < 512 → (∀ y ∈ [1,10,160,306], dot q y = false) →
      (L.filter (dot q)).length = ((List.range n).filter (fun i => dot q (ofFin u i))).length)
    (slot : ∀ x ∈ L, ∃ p, p < n ∧ ∀ q, q < 512 → (∀ y ∈ [1,10,160,306], dot q y = false) →
      dot q (ofFin u p) = dot q x) : ScalarOK L := by
  intro x hx
  obtain ⟨p,hp,agree⟩ := slot x hx
  refine ⟨ofFin v p,reflect (ofFin w p),?_,bsum_lt _ 9,?_⟩
  · rw [ofFin_lt v hp]; exact (hd.1 ⟨p,hp⟩).2.1
  · intro T good qsmall ann on
    have present : p ∈ hits u T.q := List.mem_filter.mpr ⟨List.mem_range.mpr hp,by rw [agree _ qsmall ann]; exact on⟩
    have counts := hit T.q qsmall ann
    change (L.filter (dot T.q)).length = (hits u T.q).length at counts
    constructor
    · intro tight
      have hh : (hits u T.q).length = T.h := counts ▸ tight
      obtain ⟨a,ha,himage,hbit⟩ := tight_preimage hd T good present hh
      have image := image_of_preimage T good ha himage
      have kill : T.Kill (ofFin v p) := fun k _ hk => tight_silent hd T good present hh hk
      refine ⟨image,kill,?_⟩
      have kernel : mul T.q (a ^^^ mul T.back (reflect (ofFin w p))) = 0 := by
        rw [mul_add,himage,image,Nat.xor_self]
      have silent := tight_silent hd T good present hh kernel
      rw [read_add,hbit] at silent
      cases bit : dot (mul T.back (reflect (ofFin w p))) (ofFin v p) <;> simp_all
    · intro spare
      have hh : (hits u T.q).length = T.h+1 := counts ▸ spare
      by_cases image : T.Image (reflect (ofFin w p))
      · exact Or.inl image
      · right
        intro k small kernel
        cases bit : dot k (ofFin v p) with
        | false => rfl
        | true =>
          obtain ⟨a,ha,he⟩ := one_spare_image hd T good present hh small kernel bit
          exact False.elim (image (image_of_preimage T good ha he))

end Mission53.RR.Q321
#print axioms Mission53.RR.Q321.scalar_ok
