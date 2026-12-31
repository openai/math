module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Class

/-! Compatibility of Picard and localization (geometric convention). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasPicard K] [HasLoc K]

class LocPicard : Prop where
  fin {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : FinPlace F) (x) :
    picardGeom K ι (locFin K ι v x) =
      IdeleClass.single v (LocalWeil.classGeom _ x.1)
  inf {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : InfinitePlace F) (x) :
    picardGeom K ι (locInf K ι v x) =
      IdeleClass.single v (LocalWeil.classGeom _ x)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
