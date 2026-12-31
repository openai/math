module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.GroupTheory.Langlands.TopAb

/-! The Picard map as abelianization (interface). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open GroupTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasPicard K]

class PicardAb : Prop where
  arith {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    IsTopAb (picard K ι)
  geom {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    IsTopAb (picardGeom K ι)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
