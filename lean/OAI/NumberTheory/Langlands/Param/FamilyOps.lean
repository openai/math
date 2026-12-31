module

public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.ParamFamily.Basic

/-! Operations on localizations. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.Param

open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K] {K ι} (P Q : Param (ZF K ι))

lemma locFamily_compatibleDim : P.locFamily.CompatibleDim where
  finite _ := dim_comp ..
  infinite _ := dim_comp ..

@[simp] lemma locFamily_zero : (0 : Param (ZF K ι)).locFamily = 0 :=
  ParamFamily.ext dim_zero rfl rfl

@[simp] lemma locFamily_one : (1 : Param (ZF K ι)).locFamily = 1 :=
  ParamFamily.ext dim_one rfl rfl

@[simp] lemma locFamily_add : (P + Q).locFamily = P.locFamily + Q.locFamily :=
  ParamFamily.ext (dim_add ..) rfl rfl

@[simp] lemma locFamily_mul : (P * Q).locFamily = P.locFamily * Q.locFamily :=
  ParamFamily.ext (dim_mul ..) rfl rfl

@[simp] lemma locFamily_dual : P.dual.locFamily = P.locFamily.dual :=
  ParamFamily.ext (dim_dual ..)
    (funext fun _ ↦ (dual_comp _ _).symm) (funext fun _ ↦ (dual_comp _ _).symm)

end OAI.NumberTheory.Langlands.Param
