module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Box
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.MainProof
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps
import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.Param.CompositeTensor
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! Tensor box laws via coefficient. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open Fun Isobar Param

variable [HasCoeff K] [Corr K] [HasLoc K] [LocSM1 K] [ParamCorr K]

theorem Fun.boxCoeff : BoxCoeff K := by
  intro F _ _ ι I J
  let n := ![I.rank, J.rank]
  obtain ⟨V, h, hV⟩ := mainCoeff K ι _ ![I, J]
    ((piStd_isContinuous n 0).tensor (piStd_isContinuous n 1))
    (by intro j; fin_cases j <;> rfl)
  rw [h.tensor] at hV
  exact hV

theorem Isobar.globalParam_box (I J : Isobar F) :
    (I.box J).globalParam K ι = I.globalParam K ι * J.globalParam K ι :=
  (boxCoeff K ι I J).eq

include K in
theorem Fun.box [Stabilizers K] [WeakCorr K] : Box F := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  constructor
  · intro I J
    rw [(boxCoeff K ι I J).rank, dim_mul, I.dim K ι, J.dim K ι]
  · intro I J v
    simp only [ParamCorr.params K ι, globalParam_box, locFamily_finite, Param.locFin]
    exact comp_mul ..
  · intro I J v
    simp only [ParamCorr.params K ι, globalParam_box, locFamily_infinite, Param.locInf]
    exact comp_mul ..
  · intro I J
    apply globalParam_injective K ι
    rw [globalParam_box, globalParam_box, mul_comm]
  · intro I J A
    apply globalParam_injective K ι
    simp only [globalParam_box, mul_assoc]
  · intro I J A
    apply globalParam_injective K ι
    simp only [globalParam_box, globalParam_add, add_mul]
  · intro I
    apply globalParam_injective K ι
    rw [globalParam_box, globalParam_zero, zero_mul]
  · intro I J A
    rw [pairing_globalParam K ι, pairing_globalParam K ι, globalParam_box, globalParam_box,
      globalParam_dual,
      (I.unitary K ι).homDim_mul_left (J.unitary K ι) (A.unitary K ι), mul_comm]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
