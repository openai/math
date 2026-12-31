module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.AF.AFPair

/-! # Generic arrows on wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {R S : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {X Y : C}

namespace AF

variable (F : AF C R.B)

/-- Graph as a wire cut. -/
abbrev genGraph (f : Mor (F.bundle X).gen (F.bundle Y).gen) :
    (F.bundle (bip X Y)).Cut :=
  (F.seq R.gen).graphSb f

end AF

namespace ArithmeticIntersections.Arith.BasedAddMap

variable {F : AF C R.B} {G : AF C S.B} (m : BasedAddMap F G)

/-- Image generic arrow, conjugated to match target wires. -/
def arrow (f : Mor (F.bundle X).gen (F.bundle Y).gen) :
    Mor (G.bundle X).gen (G.bundle Y).gen :=
  (m.giso X).inv ≫ₐ m.g.map f ≫ₐ (m.giso Y).hom

