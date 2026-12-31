module

public import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.Tensor.GaussianMore
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Bounds on width in terms of support inequalities
-/

public section

open scoped RealInnerProductSpace
open ProbabilityTheory MeasureTheory

namespace OAI.NumberTheory.Langlands.Tensor

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def ballWidth : ℝ :=
  letI := borel E
  Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂(stdGaussian E)

theorem ballWidth_nonneg : 0 ≤ ballWidth E := by
  let := borel E
  unfold ballWidth
  exact mul_nonneg (by positivity) (integral_nonneg fun u => norm_nonneg u)

variable {E} {s t v : Finset E}

theorem meanWidth_linear_combo {a b : ℝ}
    (h : ∀ u, suppFun s u = a * suppFun t u + b * suppFun v u) :
    meanWidth s = a * meanWidth t + b * meanWidth v := by
  borelize E
  simp_rw [meanWidth_eq, h]
  rw [integral_add ((integrable_suppFun _).const_mul _) ((integrable_suppFun _).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

theorem meanWidth_le_add_ball {r : ℝ}
    (h : ∀ u, suppFun s u ≤ suppFun t u + r * ‖u‖) :
    meanWidth s ≤ meanWidth t + r * ballWidth E := by
  borelize E
  have hi : Integrable (fun u => r * ‖u‖) (stdGaussian E) :=
    IsGaussian.integrable_id.norm.const_mul _
  have j := integral_mono (integrable_suppFun _) ((integrable_suppFun t).add hi) h
  rw [integral_add' (integrable_suppFun _) hi, integral_const_mul] at j
  rw [meanWidth_eq, meanWidth_eq]
  refine (mul_le_mul_of_nonneg_left j (by positivity)).trans_eq ?_
  unfold ballWidth
  ring

theorem meanWidth_tube (hs : s.Nonempty) {x : E} {r : ℝ}
    (tube : ∀ y ∈ s, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖y - t • x‖ ≤ r) :
    meanWidth s ≤ ‖x‖ + r * ballWidth E := by
  classical
  rw [← meanWidth_zero_pair]
  apply meanWidth_le_add_ball
  intro u
  rw [suppFun_pair, inner_zero_right]
  refine suppFun_le hs fun y hy => ?_
  obtain ⟨t, ht, ht', h⟩ := tube _ hy
  have hb := (real_inner_le_norm u _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [inner_sub_right, real_inner_smul_right] at hb
  have hx : t * ⟪u, x⟫ ≤ max 0 ⟪u, x⟫ :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) ht).trans
      (mul_le_of_le_one_left (le_max_left ..) ht')
  linarith only [hb, hx]

end OAI.NumberTheory.Langlands.Tensor
