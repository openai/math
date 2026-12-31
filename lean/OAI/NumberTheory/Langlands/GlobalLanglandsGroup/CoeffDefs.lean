module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.CompactURep

/-! Coefficient assignment (E convention = dual of X, reads Satake at geometric Frobenius). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Assignment for each field and embedding. No properties;
only positive ranks matter. -/
class HasCoeff where
  coeff {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) {n : ℕ} (π : UCusp F n) : URep.Class (ZF K ι)

variable [HasCoeff K] {n : ℕ}

/-- Coefficient = E = Xᵛ. -/
abbrev coeff (π : UCusp F n) : URep.Class (ZF K ι) :=
  HasCoeff.coeff ι π

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
