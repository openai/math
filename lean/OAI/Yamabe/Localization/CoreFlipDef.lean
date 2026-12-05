module

public import OAI.Yamabe.Monopole.RotationGroup
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-! Fixed rotation for passing between core coordinate conventions. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Monopole
open scoped Yamabe.NormedInstances

def coreFlip : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => E4.mk (-x 0) (x 2) (x 1) (x 3)
      map_add' := by intros; ext i; fin_cases i <;> simp [add_comm]
      map_smul' := by intros; ext i; fin_cases i <;> simp }

lemma coreFlip_apply (x : E4) :
    coreFlip x = E4.mk (-x 0) (x 2) (x 1) (x 3) := rfl

lemma coreFlip_involutive : Function.Involutive coreFlip := by
  intro x
  simp [coreFlip_apply]

def coreFlipIsom : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearMap := coreFlip
  invFun := coreFlip
  left_inv := coreFlip_involutive
  right_inv := coreFlip_involutive
  norm_map' := by
    intro x
    change ‖coreFlip x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [E4.norm_sq_eq_sum, Fin.sum_univ_succ, coreFlip_apply]
    ring

lemma coreFlip_det : coreFlip.toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix E4.basis.toBasis]
  rw [Matrix.det_succ_row_zero]
  simp [LinearMap.toMatrix_apply, coreFlip_apply]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, coreFlip_apply]

def coreFlipSO : SO4 :=
  SO4.mk coreFlipIsom (show 0 < coreFlip.toLinearMap.det by rw [coreFlip_det]; exact one_pos)

lemma coreFlipSO_val : SO4.val coreFlipSO = coreFlipIsom := rfl

lemma coreFlipSO_mat : SO4.mat coreFlipSO = coreFlip := rfl

end Yamabe.Localization.Holonomy

end

end OAI
