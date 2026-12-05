module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OAI

/-! The conformal factor in stereographic charts (for lengths). -/

public section

open scoped ContDiff InnerProductSpace

namespace Yamabe.RoundSphere

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length factor for the round metric. -/
@[expose] def conformalFactor (x : E) : ℝ := 2 / (1 + ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem conformalFactor_pos (x : E) : 0 < conformalFactor x := by
  unfold conformalFactor
  positivity

theorem conformalFactor_contDiff : ContDiff ℝ ∞ (conformalFactor (E := E)) := by
  exact contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun x => by positivity)

theorem conformalFactor_hasFDerivAt (x : E) :
    HasFDerivAt conformalFactor ((-(conformalFactor x) ^ 2) • innerSL ℝ x) x := by
  have hs : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := ((hasFDerivAt_inv hs).comp x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).const_mul 2
  rw [show conformalFactor = (fun x : E => 2 * (1 + ‖x‖ ^ 2)⁻¹) from funext fun _ => div_eq_mul_inv _ _]
  apply h.congr_fderiv
  ext y
  simp [innerSL_apply_apply, smul_eq_mul, ← inv_pow]
  ring

end

end Yamabe.RoundSphere

end

end OAI
