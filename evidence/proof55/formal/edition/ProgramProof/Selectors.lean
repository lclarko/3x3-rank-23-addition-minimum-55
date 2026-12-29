import ProgramProof.Coefficients
import Mission53.Upper
/-!
Conversely, signed coefficient circuits can be read through actual ports.
This proof preserves all three programs. The concrete upper program below
uses the exact output indices of the retained certificate.
-/
namespace Mission53.Run
open AddLB

theorem port_of_signed {n : Nat} {P : ZSLP} {x : Data} (h : SignedVal n P x) :
    ∃ p : Port, p.signed n P ∧ ∀ j, j < n → p.coeff n P j = x j := by
  obtain ⟨v,hv,c,hc,e⟩ := h
  exact ⟨⟨v,c⟩,⟨hv,hc⟩,e⟩

theorem read_ports {a : BilinAlgZ} (h : Signed a) :
    ∃ s : Program, Ordinary s ∧ Works s ∧
      s.PA = a.PA ∧ s.PB = a.PB ∧ s.PC = a.PC ∧ Represents s a.u a.v a.w := by
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice (fun t => port_of_signed (h.formsA t))
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice (fun t => port_of_signed (h.formsB t))
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice
    (fun g : Fin 9 => port_of_signed (h.formsC g.val g.isLt))
  let out : Nat → Port := fun e => if h : e < 9 then r ⟨tr e,tr_lt h⟩ else ⟨0,1⟩
  let s : Program := ⟨a.PA,a.PB,a.PC,p,q,out⟩
  have legal : ∀ e, e < 9 → (s.C e).signed 23 s.PC := by
    intro e he
    change (out e).signed 23 a.PC
    simp only [out,he,dite_true]
    exact (hr _).1
  have ordinary : Ordinary s := {
    wfA := a.hA.1
    wfB := a.hB.1
    wfC := a.hC.1
    portsA := fun t => (hp t).1.1
    portsB := fun t => (hq t).1.1
    portsC := fun e he => (legal e he).1
    gatesA := h.gatesA
    gatesB := h.gatesB
    gatesC := h.gatesC
    signsA := fun t => (hp t).1.2
    signsB := fun t => (hq t).1.2
    signsC := fun e he => (legal e he).2
  }
  have rep : Represents s a.u a.v a.w := by
    refine ⟨fun t => (hp t).2,fun t => (hq t).2,?_⟩
    intro g hg t
    have eq : out (tr g) = r ⟨g,hg⟩ := by
      simp only [out,tr_lt hg,dite_true]
      exact congrArg r (Fin.ext (tr_twice hg))
    change (out (tr g)).coeff 23 a.PC t.val = _
    rw [eq]
    simpa only [rowDZ, t.isLt, dite_true] using (hr ⟨g,hg⟩).2 t.val t.isLt
  exact ⟨s,ordinary,(correct_iff rep).mpr a.decomp,rfl,rfl,rfl,rep⟩

def Possible (c : Nat) : Prop := ∃ s : Program, Ordinary s ∧ Works s ∧ s.cost = c
def Minimum (c : Nat) : Prop := Possible c ∧ ∀ d, Possible d → c ≤ d

theorem possible_iff (c : Nat) : Possible c ↔ Attains c := by
  constructor
  · rintro ⟨s,h,ok,e⟩
    exact ⟨compile s h.toLegal ok, compile_signed h ok, e⟩
  rintro ⟨a,h,e⟩
  obtain ⟨s,w,ok,A,B,C,_⟩ := read_ports h
  refine ⟨s,w,ok,?_⟩
  rwa [Program.cost,A,B,C]

theorem minimum_iff (c : Nat) : Minimum c ↔ Optimal c := by
  simp only [Minimum,Optimal,possible_iff]

def witness : Program where
  PA := Upper.PA
  PB := Upper.PB
  PC := Upper.PC
  A := fun t => ⟨Upper.PAOutputs.getD t.val 0,1⟩
  B := fun t => ⟨Upper.PBOutputs.getD t.val 0,1⟩
  C := fun e => ⟨Upper.PCOutputs.getD e 0,1⟩

theorem standard_witness : Ordinary witness where
  wfA := Upper.wfA
  wfB := Upper.wfB
  wfC := Upper.wfC
  portsA := fun t => (Upper.checkedA t).1
  portsB := fun t => (Upper.checkedB t).1
  portsC := by
    intro e he
    change Upper.PCOutputs.getD e 0 < 23 + Upper.PC.length
    have q : Upper.PCOutputs.getD (tr (tr e)) 0 < 23 + Upper.PC.length :=
      (Upper.checkedC ⟨tr e,tr_lt he⟩).1
    rwa [tr_twice he] at q
  gatesA := Upper.gatesA
  gatesB := Upper.gatesB
  gatesC := Upper.gatesC
  signsA := fun _ => Or.inl rfl
  signsB := fun _ => Or.inl rfl
  signsC := fun _ _ => Or.inl rfl

theorem witness_rep : Represents witness Upper.u Upper.v Upper.w := by
  constructor
  · intro t j hj
    change 1 * _ = _
    rw [Int.one_mul]
    exact (Upper.checkedA t).2 ⟨j,hj⟩
  · intro t j hj
    change 1 * _ = _
    rw [Int.one_mul]
    exact (Upper.checkedB t).2 ⟨j,hj⟩
  · intro g hg t
    change 1 * zval 23 Upper.PC (Upper.outputC g) t.val = _
    rw [Int.one_mul]
    simpa only [rowDZ,t.isLt,dite_true] using (Upper.checkedC ⟨g,hg⟩).2 t

/-- A concrete program on arbitrary integer entries, with no external
numerical or finite-search assumptions. -/
theorem upper :
    Ordinary witness ∧ Works witness ∧ witness.cost = 55 :=
  ⟨standard_witness,(correct_iff witness_rep).mpr Upper.decomp,Upper.exact_cost.2.2.2⟩

theorem upper55 : Possible 55 := ⟨witness,upper⟩

end Mission53.Run
#print axioms Mission53.Run.possible_iff
#print axioms Mission53.Run.upper
