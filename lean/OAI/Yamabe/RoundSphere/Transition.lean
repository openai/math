module

public import Mathlib.Analysis.Quaternion
public import OAI.Yamabe.RoundSphere.ConformalFactor
public import OAI.Yamabe.Monopole.QuaternionBasic
public import OAI.Yamabe.E4.Quaternion
import Mathlib.Tactic.FieldSimp

namespace OAI

public section

open scoped ContDiff Quaternion

namespace Yamabe.RoundSphere.ChartTransition

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (Q : E ≃ₗᵢ[ℝ] ℍ)

@[expose] def trans (x : E) := Q.symm (-(Q x)⁻¹)

theorem trans_self (x : E) : trans Q (trans Q x) = x := by simp [trans]

theorem trans_norm (x : E) : ‖trans Q x‖ = ‖x‖⁻¹ := by simp [trans]

theorem trans_ne {x : E} (hx : x ≠ 0) : trans Q x ≠ 0 := by
  rw [← norm_ne_zero_iff, trans_norm]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx)

@[expose] def conjug : E ≃ₗᵢ[ℝ] E :=
  letI : StarModule ℝ ℍ := ⟨fun r a => by ext <;> simp⟩
  let s : ℍ ≃ₗᵢ[ℝ] ℍ := starₗᵢ ℝ
  Q.trans (s.trans Q.symm)

theorem trans_eq (x : E) : trans Q x = -(‖x‖ ^ 2)⁻¹ • conjug Q x := by
  unfold trans
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, Q.norm_map,
    ← neg_smul, map_smul, ← sq]
  rfl

theorem conjug_trans (x : E) : conjug Q (trans Q x) = -(‖x‖ ^ 2)⁻¹ • x := by
  rw [trans_eq, map_smul]
  congr 1
  change Q.symm (star (Q (Q.symm (star (Q x))))) = x
  simp

theorem trans_smooth : ContDiffOn ℝ ∞ (trans Q) {0}ᶜ := by
  rw [funext (trans_eq Q)]
  exact (((contDiff_norm_sq ℝ).contDiffOn.inv (fun x (hx : x ≠ 0) ↦ by positivity)).neg).fun_smul
    (conjug Q).toContinuousLinearEquiv.contDiff.contDiffOn

theorem trans_deriv {x : E} (hx : x ≠ 0) (v : E) :
    Q (fderiv ℝ (trans Q) x v) = (Q x)⁻¹ * Q v * (Q x)⁻¹ := by
  have h := Q.symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    (((hasFDerivAt_inv' ((map_ne_zero_iff _ Q.injective).mpr hx)).neg).comp x
      Q.toContinuousLinearEquiv.hasFDerivAt)
  change HasFDerivAt (trans Q) _ x at h
  rw [h.fderiv]
  simp

theorem conformalFactor_trans {x : E} (hx : x ≠ 0) :
    conformalFactor (trans Q x) = ‖x‖ ^ 2 * conformalFactor x := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold conformalFactor
  rw [trans_norm]
  field_simp
  ring

theorem trans_conformal {x : E} (hx : x ≠ 0) (v : E) :
    let u := star (‖x‖⁻¹ • Q x)
    conformalFactor (trans Q x) • Q (fderiv ℝ (trans Q) x v) = conformalFactor x • (u * Q v * u) := by
  dsimp only
  have hi : star (‖x‖⁻¹ • Q x) = ‖x‖ • (Q x)⁻¹ := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, Q.norm_map,
      smul_smul]
    rw [show ‖x‖ * (‖x‖ * ‖x‖)⁻¹ = ‖x‖⁻¹ by field_simp]
    ext <;> simp
  rw [conformalFactor_trans Q hx, trans_deriv Q hx, hi]
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  ring

end

end Yamabe.RoundSphere.ChartTransition

namespace Yamabe.RoundSphere

open Monopole

noncomputable section

/-- `−Q⁻¹` in quaternion coordinates, extended by zero. -/
@[expose] def chartTransition : E4 → E4 := ChartTransition.trans E4.quat

theorem chartTransition_quat (x : E4) : E4.quat (chartTransition x) = -(E4.quat x)⁻¹ :=
  E4.quat.apply_symm_apply _

theorem chartTransition_chartTransition (x : E4) : chartTransition (chartTransition x) = x :=
    ChartTransition.trans_self _ _

theorem chartTransition_ne {x : E4} (hx : x ≠ 0) : chartTransition x ≠ 0 :=
    ChartTransition.trans_ne _ hx

theorem norm_chartTransition (x : E4) : ‖chartTransition x‖ = ‖x‖⁻¹ := ChartTransition.trans_norm _ _

theorem chartTransition_zero :
    chartTransition 0 = 0 := by rw [← norm_eq_zero, norm_chartTransition, norm_zero, inv_zero]

/-- Unit quaternion along a ray, extended by one. -/
def unitQuaternion (x : E4) : Sp1 := by
  classical
  exact if hx : x = 0 then 1 else Sp1.mk (‖x‖⁻¹ • E4.quat x) (by
    rw [norm_smul, E4.quat.norm_map, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))

theorem unitQuaternion_zero : unitQuaternion 0 = 1 := dite_eq_left rfl

theorem coe_unitQuaternion {x : E4} (hx : x ≠ 0) : (unitQuaternion x : ℍ) = ‖x‖⁻¹ • E4.quat x := by
  unfold unitQuaternion
  rw [dite_eq_right hx]
  rfl

theorem smul_unitQuaternion (x : E4) : ‖x‖ • (unitQuaternion x : ℍ) = E4.quat x := by
  by_cases h : x = 0
  · simp [h]
  rw [coe_unitQuaternion h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem unitQuaternion_smul (x : E4) {r : ℝ} (hr : 0 < r) : unitQuaternion
    (r • x) = unitQuaternion x := by
  by_cases h : x = 0
  · simp [h]
  apply Sp1.ext
  rw [coe_unitQuaternion (smul_ne_zero hr.ne' h), coe_unitQuaternion h, map_smul,
    norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem unitQuaternion_chartTransition {x : E4} (hx : x ≠ 0) : unitQuaternion
    (chartTransition x) = -(unitQuaternion x)⁻¹ := by
  apply Sp1.ext
  rw [coe_unitQuaternion (chartTransition_ne hx), norm_chartTransition, inv_inv, chartTransition_quat, ← smul_unitQuaternion, smul_neg,
    smul_inv₀, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  rfl

theorem contDiffOn_coe_unitQuaternion :
    ContDiffOn ℝ ∞ (fun x : E4 ↦ (unitQuaternion x : ℍ)) {0}ᶜ := by
  refine (((contDiffOn_id (s := ({0}ᶜ : Set E4))).norm ℝ fun x hx ↦ hx).inv
    (fun x hx ↦ norm_ne_zero_iff.mpr (show id x ≠ 0 from hx)) |>.fun_smul
    E4.quat.toContinuousLinearEquiv.contDiff.contDiffOn).congr (fun x hx ↦ coe_unitQuaternion hx)

theorem contDiffOn_chartTransition : ContDiffOn ℝ ∞ chartTransition {0}ᶜ :=
    ChartTransition.trans_smooth _

end
end Yamabe.RoundSphere

end

end OAI
