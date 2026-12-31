module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamsBasic
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

/-! Global-local compatibility from cusp compatibility. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K] [HasLoc K]

theorem paramCorr_of_cusp
    (h : ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (π : UCusp F n),
      π.params = (coeff K ι π).toParam.locFamily) : ParamCorr K := by
  constructor
  intro F _ _ ι I
  unfold Isobar.globalParam
  induction I using Multiset.induction with
  | empty =>
    rw [Isobar.params_zero, Isobar.coeff_zero, URep.Class.toParam_zero, Param.locFamily_zero]
  | cons p I ih =>
    rw [Isobar.params_cons, Isobar.coeff_cons, URep.Class.toParam_add,
      Param.locFamily_add, ih, h ι]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
