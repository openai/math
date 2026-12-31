module

public import OAI.NumberTheory.Langlands.LocDefs

/-! Basic local compatibilities with Galois and time. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K]

class LocCompatible : Prop where
  time_fin {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : FinPlace F) (wu) :
      (locFin K ι v wu).fst = LocalWeil.ntime _ wu.1
  time_inf {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : InfinitePlace F) (w) :
      (locInf K ι v w).fst = LocalWeil.ntime _ w
  gal_fin {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : FinPlace F) (l : ClosureHom F v.Comp)
    (hl : l.base = algebraMap F v.Comp) :
      ∃ g : AbsGal F, ∀ wu,
        ZF.gal K ι (locFin K ι v wu) = g * l.galMap (LocalWeil.toGalois _ wu.1) * g⁻¹
  gal_inf {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (v : InfinitePlace F) (l : ClosureHom F v.Comp)
    (hl : l.base = algebraMap F v.Comp) :
      ∃ g : AbsGal F, ∀ w,
        ZF.gal K ι (locInf K ι v w) = g * l.galMap (LocalWeil.toGalois _ w) * g⁻¹

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
