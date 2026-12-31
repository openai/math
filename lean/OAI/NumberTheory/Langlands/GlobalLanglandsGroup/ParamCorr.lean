module

public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Coeff
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-! Global/local compatibility (isobar formulation). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K]

/-- Coefficient in parameter format (semisimple representation). -/
abbrev Isobar.globalParam (I : Isobar F) : Param (ZF K ι) := (I.coeff K ι).toParam

/-- Compatibility at every place. -/
class ParamCorr [HasLoc K] : Prop where
  local_global {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (I : Isobar F) :
    I.params = (I.globalParam K ι).locFamily

variable [HasLoc K] [ParamCorr K]

lemma ParamCorr.params (I : Isobar F) :
    I.params = (I.globalParam K ι).locFamily :=
  ParamCorr.local_global ι I

lemma ParamCorr.cusp {n : ℕ} [NeZero n] (π : UCusp F n) :
    π.params = (coeff K ι π).toParam.locFamily := by
  rw [← Isobar.params_of, ParamCorr.params K ι, Isobar.globalParam, Isobar.coeff_of]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
