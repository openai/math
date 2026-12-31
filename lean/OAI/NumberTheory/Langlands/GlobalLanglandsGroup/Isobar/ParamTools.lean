module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.HasCoefficient
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext

/-! Formal global/local parameter toolkit. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Isobar

variable [HasCoeff K] (I : Isobar F)

lemma unitary (I : Isobar F) : (I.globalParam K ι).Unitary := (I.coeff K ι).unitary_toParam

variable [Corr K]

lemma dim : (I.globalParam K ι).dim = I.rank := by
  simp only [globalParam, URep.Class.dim_toParam, dim_coeff]

lemma globalParam_injective : Function.Injective (globalParam K ι) :=
  URep.Class.toParam_injective.comp (bijective_coeff K ι).1

lemma pairing_globalParam (J : Isobar F) :
    I.pairing J = (I.globalParam K ι).homDim (J.globalParam K ι) := by
  simpa only [globalParam, URep.Class.homDim_toParam] using pairing_eq K ι I J

variable {K ι I} {V : Param (ZF K ι)}

lemma hasCoefficient (h : I.globalParam K ι = V) : I.HasCoefficient V := by
  subst V
  refine ⟨rfl, (dim _ _ _).symm, fun p ↦ ?_, ?_⟩
  · simpa only [globalParam, URep.Class.homDim_toParam] using mult_eq_homDim K ι I p
  · simp only [globalParam, URep.Class.simple_toParam, simple_coeff]

lemma exists_globalParam (h : V.Unitary) : ∃ J, globalParam K ι J = V := by
  refine ⟨isobar K ι (V.ucl h), ?_⟩
  rw [globalParam, coeff_isobar, Param.toParam_ucl]

variable (K ι) [HasLoc K] [LocSM1 K] [ParamCorr K]

include K ι in
lemma eq_of_params {J : Isobar F}
    (h : ∀ v, I.params.finite v = J.params.finite v) : I = J := by
  apply globalParam_injective K ι
  rw [ParamCorr.params K ι, ParamCorr.params K ι J] at h
  apply LocSM1.ext_aFrob
  apply Filter.Eventually.of_forall
  intro v
  exact congrFun (congrArg Param.char (h v)) _

include K ι in
lemma params_injective : Function.Injective (params (F := F)) :=
  fun _ _ e ↦ eq_of_params K ι fun _ ↦ by rw [e]

variable {K ι}

/-- Recipe for totalized transfers defined by any predicate characterized
on the expected parameter and separating finite-place parameters. -/
lemma recipe (P : Isobar F → Prop)
    (hu : V.Unitary)
    (hP : ∀ A : Isobar F, A.params = V.locFamily → P A)
    (h : ∀ A B, P A → P B → ∀ v, A.params.finite v = B.params.finite v) :
    let T := Classical.epsilon P
    T.HasCoefficient V ∧ ∀ A, P A ↔ A = T := by
  obtain ⟨J, hJ⟩ := exists_globalParam hu
  have hj := hP J (by rw [ParamCorr.params K ι, hJ])
  intro T
  have ht : P T := Classical.epsilon_spec ⟨_,hj⟩
  have e A : P A ↔ A = T :=
    ⟨fun ha ↦ eq_of_params K ι (h A T ha ht), fun he ↦ he.symm ▸ ht⟩
  exact ⟨(e J).mp hj ▸ hasCoefficient hJ, e⟩

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
