module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fork

/-! Using Fork now for enlarging test permissions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Enlarges
variable {I D ι : Type} {M : Machine I} {U : UFrame I}
  [AddCommGroup D] {P Q : Program M U D ι} (h : P.Enlarges Q)

def Fresh (x : Q.Packet) : Prop :=
  ∀ p, Compatible x (h.inc.obj p)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Enlarges
