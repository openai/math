module

public import OAI.Probability.Langlands.NormalCall
public import OAI.NumberTheory.Langlands.Gaussian.Iid

/-! # Upper call bound in the dyadic central limit theorem -/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

lemma Gaussian.dyadic_call {μ : ℕ → Measure ℝ}
    (h : ∀ n, μ (n+1) = μ n ∗ μ n) (h0 : IsCenteredL2 (μ 0))
    {d : ℝ} (hd : variance id (μ 0) = d ^ 2)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, callPayoff (μ n) (√(2 ^ n)*t) ≤
      √(2 ^ n) * (normalCall d t + ε) := by
  let ν n := (μ n).map ((√(2 ^ n))⁻¹ * ·)
  have hc n : IsCenteredL2 (ν n) := (Gaussian.centered_iid h h0 n).scale _
  have hp n := (hc n).prob
  let R := 2*(d^2+1)/ε
  have hR : 0 < R := by unfold R; positivity
  let f : BoundedContinuousFunction ℝ ℝ :=
    { toFun := fun x ↦ min (max (x-t) 0) R
      continuous_toFun := by fun_prop
      map_bounded' := by
        refine ⟨R, fun x y ↦ ?_⟩
        rw [Real.dist_eq, abs_le]
        have h1 := le_min (le_max_right (x-t) _) hR.le
        have h2 := le_min (le_max_right (y-t) _) hR.le
        constructor
        · linarith [min_le_right (max (y-t) 0) R]
        · linarith [min_le_right (max (x-t) 0) R] }

  have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (Gaussian.dyadic_iid h h0) f
  change Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop
    (nhds (∫ x, f x ∂gaussianReal 0 (variance id (μ 0)).toNNReal)) at lim
  rw [hd] at lim
  have ub : (∫ x, f x ∂gaussianReal 0 (d^2).toNNReal) ≤ normalCall d t :=
    integral_mono (f.integrable _)
      (integrable_hinge ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)) t)
      (fun _ ↦ min_le_left ..)
  filter_upwards [lim.eventually (gt_mem_nhds (lt_add_of_le_of_pos ub (half_pos he)))] with n hn
  have v : (∫ x, x^2 ∂ν n) = d^2 := by
    rw [← variance_of_integral_eq_zero (by fun_prop) (hc n).mean]
    exact (Gaussian.variance_iid h h0 n).trans hd
  have hh : callPayoff (ν n) t ≤ ∫ x, f x + x^2/R ∂ν n := by
    refine integral_mono
      (integrable_hinge ((hc n).memLp.integrable (by norm_num)) t)
      ((f.integrable _).add ((hc n).integrable_sq.div_const _)) (fun x ↦ ?_)
    change max (x-t) 0 ≤ min (max (x-t) 0) R + x^2/R
    rw [← min_add_add_right]
    refine le_min (le_add_of_nonneg_right (by positivity)) (max_le ?_ (by positivity))
    field_simp
    nlinarith [sq_nonneg (R-x)]
  rw [integral_add (f.integrable _) ((hc n).integrable_sq.div_const _), integral_div, v] at hh
  have : d^2/R ≤ ε/2 := by
    rw [div_le_iff₀ hR, show ε/2 * R = d^2+1 from by unfold R; field_simp]
    linarith
  have hh' : callPayoff (ν n) t ≤ normalCall d t + ε := by linarith
  rw [← inv_mul_le_iff₀ (by positivity),
    ← callPayoff_map_mul _ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  exact hh'

end OAI.NumberTheory.Langlands
