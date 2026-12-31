module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties

/-! Coefficient parameter operations. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Isobar

variable [HasCoeff K] (I J : Isobar F)

lemma globalParam_add : (I + J).globalParam K ι = I.globalParam K ι + J.globalParam K ι := by
  simp only [globalParam, coeff_add, URep.Class.toParam_add]

lemma globalParam_zero : globalParam K ι 0 = 0 := by
  rw [globalParam, coeff_zero, URep.Class.toParam_zero]

lemma globalParam_dual [Stabilizers K] [WeakCorr K] :
    I.dual.globalParam K ι = (I.globalParam K ι).dual := by
  simp only [globalParam, coeff_dual, URep.Class.toParam_dual]

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
