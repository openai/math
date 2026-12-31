module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCDefs
public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-! # Compatibility of local and global correspondences -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [HasCoeff K]


/-- Compatibility of coeff with LLC at finite places, P6 loc:main. -/
class RecMatch : Prop where
  loc {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ} [NeZero n] (π : UCusp F n) (v : FinPlace F) :
    (coeff K ι π).toParam.locFin v = localRec (π.loc v).toIrr

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
