module

public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Transport displacements along resizes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Resize

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory ProbabilityTheory

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} {S T : LMS C t} {p : S.Section} {c : ℝ}
  {A : Row C}

theorem gap_apply (f : Resize p c T) (x y : S A) :
    gap (f x) (f y) = c * gap x y := by
  rw [gap_eq, gap_eq, ← f.map_sup, f.rk_eq, f.rk_eq]
  ring

theorem displacement_apply (f : Resize p c T) (x y : S A) :
    displacement (f x) (f y) = (displacement x y).map (c * ·) := by
  apply displacement_eq
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      ((integrable_displacement x y).const_mul _)
  · intro s
    rw [← mul_div_cancel₀ s f.pos.ne', callPayoff_map_mul _ f.pos.le,
      callPayoff_displacement, ← f.map_shift, f.gap_apply]

variable (f : Resize (0 : S.Section) c T)

theorem centered_apply (x : S A) : T.Centered (f x) ↔ S.Centered x := by
  unfold Centered
  rw [← f.map_mul, f.dist_zero, f.dist_zero, mul_pow, mul_pow, mul_left_comm (2:ℝ),
    mul_right_inj' (pow_ne_zero 2 f.pos.ne')]
  rfl

theorem gaussian_apply (x : S A)
    (h : displacement 0 x = gaussianReal 0 (dist x 0 ^ 2).toNNReal) :
    displacement 0 (f x) = gaussianReal 0 (dist (f x) 0 ^ 2).toNNReal := by
  have : f (0 : S A) = 0 := f.map_center A

  rw [← this, f.dist_eq, f.displacement_apply, h, gaussianReal_map_const_mul, mul_zero,
    mul_pow, Real.toNNReal_mul (sq_nonneg _)]
  rw [show (c ^ 2).toNNReal = NNReal.mk (c ^ 2) (sq_nonneg c) from
    Subtype.ext (Real.coe_toNNReal _ (sq_nonneg c))]

end OAI.NumberTheory.Langlands.LMS.Resize
