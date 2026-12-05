module

public import OAI.Yamabe.Surgery.Drilling.TaperData
import OAI.Yamabe.Surgery.Drilling.TaperInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper

open Profiles Real Set

private theorem inv {a : ℝ} (ha : a ∈ Icc 0 1) : (shape a).IsInvertible := by
  exact ⟨((shape a).toLinearMap.equivOfDetNeZero
    (shape_det_pos ha).ne').toContinuousLinearEquiv, rfl⟩

private theorem bounds : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc 0 1,
    ‖shape a‖ ≤ C ∧ ‖(shape a).inverse‖ ≤ C := by
  let f := fun a : ℝ ↦ max ‖shape a‖ ‖(shape a).inverse‖
  have hc : ContinuousOn f (Icc 0 1) := by
    intro a ha
    have h := shape_smooth.continuous.continuousAt (x := a)
    have hj := ((inv ha).contDiffAt_map_inverse (n:=0)).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact h.norm.max (hj.comp h).norm
  obtain ⟨c,hc⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact ⟨max c 1, zero_lt_one.trans_le (le_max_right ..), fun _ ha ↦
    max_le_iff.mp ((hc (mem_image_of_mem _ ha)).trans (le_max_left ..))⟩

public theorem frame_core_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t : ℝ,
      ∃ h ∈ Icc (exp (-R)) 1, (t ≤ 0 → h ≤ exp (-R/2)) ∧
      ∃ M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        M.toContinuousLinearMap = (profile R t 0).frame ∧
        ‖M.toContinuousLinearMap‖ ≤ C * h ∧
        h * ‖M.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := bounds
  refine ⟨C,hC,?_⟩
  intro R hR t
  set h := torusScale R t 0
  have hp : 0 < h := torusScale_pos ..
  refine ⟨h,torusScale_mem hR t 0,?_,?_⟩
  · intro ht
    apply exp_le_exp.mpr
    rw [(phases_zero ht).2.2]
    linarith
  obtain ⟨e,he⟩ := inv (blend_mem t 0)
  obtain ⟨hb,hj⟩ := hbound _ (blend_mem t 0)
  rw [← he] at hb hj
  let u := Units.mk0 h hp.ne'
  refine ⟨u • e, ?_, ?_, ?_⟩
  · rw [profile_def, frame, ← he]
    rfl
  · change ‖h • e.toContinuousLinearMap‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hp.le
  · rw [ContinuousLinearEquiv.symm_smul]
    change h * ‖h⁻¹ • e.symm.toContinuousLinearMap‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp,
      mul_inv_cancel_left₀ hp.ne']
    simpa using hj

end Yamabe.Surgery.Drilling.Taper

end OAI
