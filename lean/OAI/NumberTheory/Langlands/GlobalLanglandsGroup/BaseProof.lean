module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.IndMore
import OAI.NumberTheory.Langlands.TensorIndUnitary
import OAI.NumberTheory.Langlands.UOpsInd

/-! # Field transfers via localization -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (f : F →+* E)
  {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}
  [HasCoeff K] [Corr K] [HasLoc K] [LocSM1 K] [ParamCorr K]

namespace Isobar

variable {K} {V : Param (ZF K ι)} {P : ParamFamily.Actual F}

theorem ofParams_coeff (hu : V.Unitary) (h : V.locFamily = P) :
    (ofParams P).HasCoefficient V :=
  (recipe (fun A ↦ A.params = P) hu
    (fun _ e ↦ e.trans h)
    (fun _ _ h₁ h₂ _ ↦ by rw [h₁, h₂])).1

theorem HasCoefficient.solves {A : Isobar F} (hA : A.HasCoefficient V)
    (h : V.locFamily = P) : A.Solves P := by
  have e : A.params = P := by rw [ParamCorr.params K ι, hA.eq, h]
  exact ⟨e, fun B ↦ by rw [← e]; exact eq_of_params K ι⟩

end Isobar

namespace Fun

open Isobar Param
variable [LocMackey K]

theorem baseCoeff (a : MotionArc K ι κ) : BaseCoeff K a where
  bc A := by
    apply ofParams_coeff ((A.unitary K ι).comp a.map)
    rw [ParamCorr.params K ι]
    exact locFamily_arc ..
  ai B := by
    have hu : ((B.globalParam K κ).ind a.map).Unitary :=
      (rep_ind _ a.paramGoodInd).unitary.mpr
        (FRep.UNITARY.ind (B.unitary K κ) a.map_isOpenEmbedding)
    apply ofParams_coeff hu
    rw [ParamCorr.params K κ]
    exact locFamily_ind ..
  ti B := by
    apply ofParams_coeff ((B.unitary K κ).tind a.map)
    rw [ParamCorr.params K κ]
    exact locFamily_tind ..

include K in
theorem base [Stabilizers K] [WeakCorr K] : Base f := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  let κ := ClosureHom.of (algebraMap ℚ E)
  obtain ⟨a, e⟩ := MotionArc.exists_arc K ι κ (.of f)
  rw [← show a.f.base = f from congrArg ClosureHom.base e]
  have h := baseCoeff K a
  constructor
  · intro A b
    apply (h.bc A).solves
    rw [ParamCorr.params K ι]
    exact locFamily_arc ..
  · intro B b
    apply (h.ai B).solves
    rw [ParamCorr.params K κ]
    exact locFamily_ind ..
  · intro B b
    apply (h.ti B).solves
    rw [ParamCorr.params K κ]
    exact locFamily_tind ..
  · intro A
    apply globalParam_injective K κ
    rw [globalParam_dual, (h.bc _).eq, (h.bc _).eq, globalParam_dual, dual_comp]
  · intro B
    apply globalParam_injective K ι
    rw [globalParam_dual, (h.ai _).eq, (h.ai _).eq, globalParam_dual, dual_ind]
  · intro B
    apply globalParam_injective K ι
    rw [globalParam_dual, (h.ti _).eq, (h.ti _).eq, globalParam_dual, dual_tind]
  · intro A B
    rw [pairing_globalParam K κ, pairing_globalParam K ι, (h.bc A).eq, (h.ai B).eq,
      homDim_ind _ _ a.paramGoodInd]
  · intro A B
    apply globalParam_injective K ι
    rw [(h.ai _).eq, globalParam_box, globalParam_box, (h.bc A).eq, (h.ai B).eq, mul_ind]

end Fun

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
