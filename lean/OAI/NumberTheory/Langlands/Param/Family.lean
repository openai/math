module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.ParamFamily.Defs

/-! Family of localizations. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.Param

open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K] {K ι} (P : Param (ZF K ι))

def locFamily : ParamFamily.Actual F where
  dim := P.dim
  finite := P.locFin
  infinite := P.locInf

@[simp] lemma locFamily_dim : P.locFamily.dim = P.dim := rfl

@[simp] lemma locFamily_finite : P.locFamily.finite = P.locFin := rfl

@[simp] lemma locFamily_infinite : P.locFamily.infinite = P.locInf := rfl

end OAI.NumberTheory.Langlands.Param
