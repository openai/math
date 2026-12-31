module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs

/-! The representation matching at arithmetic Frobenius. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K]

/-- X of P6. -/
def xRep {n : ℕ} (π : UCusp F n) : URep.Class (ZF K ι) :=
  (coeff K ι π).dual

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
