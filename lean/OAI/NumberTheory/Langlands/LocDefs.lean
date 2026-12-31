module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.SU2Basic
public import OAI.NumberTheory.Langlands.ParamDefs

/-! Localization data (unconstrained). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

class HasLoc where
  fin {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : FinPlace F) :
    LocalWeil v.Comp × SU2 →ₜ* ZF K ι
  inf {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : InfinitePlace F) :
    LocalWeil v.Comp →ₜ* ZF K ι

variable [HasLoc K]

abbrev locFin (v : FinPlace F) : LocalWeil v.Comp × SU2 →ₜ* ZF K ι :=
  HasLoc.fin ι v

abbrev locInf (v : InfinitePlace F) : LocalWeil v.Comp →ₜ* ZF K ι :=
  HasLoc.inf ι v

variable {K ι}

abbrev _root_.OAI.NumberTheory.Langlands.Param.locFin (P : Param (ZF K ι)) (v : FinPlace F) :
    Param (LocalWeil v.Comp × SU2) :=
  P.comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locFin K ι v)

abbrev _root_.OAI.NumberTheory.Langlands.Param.locInf (P : Param (ZF K ι)) (v : InfinitePlace F) :
    Param (LocalWeil v.Comp) :=
  P.comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locInf K ι v)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
