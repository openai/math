module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analytic integrals by local domination
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory Set Function Filter Topology
open Complex
open scoped Classical Real ENNReal NNReal ContDiff ComplexConjugate


open Metric

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {z : ℂ} {F : ℂ → X → ℂ} {b : X → ℝ}
lemma analytic_integral {U : Set ℂ} (hu : U ∈ 𝓝 z)
    (hm : ∀ w, AEStronglyMeasurable (F w) μ)
    (hb : Integrable b μ)
    (ha : ∀ᵐ x ∂μ, ∀ w ∈ U, DifferentiableAt ℂ (F · x) w ∧ ‖F w x‖ ≤ b x) :
    Integrable (F z) μ ∧ AnalyticAt ℂ (fun w => ∫ x, F w x ∂μ) z := by
  have hi w (hw : w ∈ U) := hb.mono' (hm w) (ha.mono fun x h => (h w hw).2)
  refine ⟨hi z (mem_of_mem_nhds hu), analyticAt_iff_eventually_differentiableAt.mpr ?_⟩
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hu
  have hp := half_pos hr
  let V := ball z (r/2)
  have small {w} (hw : w ∈ V) : closedBall w (r/2) ⊆ U := by
    apply subset_trans _ hU
    intro x hx
    rw [mem_closedBall] at hx
    unfold V at hw; rw [mem_ball] at hw ⊢
    linarith [dist_triangle x w z]
  have sub : V ⊆ U := fun _ hw => small hw (mem_closedBall_self hp.le)
  let d w x := deriv (F · x) w
  filter_upwards [show V ∈ 𝓝 z from ball_mem_nhds _ hp] with w hw
  have dm : AEStronglyMeasurable (d w) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] w) (f := fun y x => slope (F · x) w y)
      (fun y => aestronglyMeasurable_const.smul ((hm y).sub (hm w)))
      (ha.mono fun x h => (h w (sub hw)).1.hasDerivAt.tendsto_slope)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show V ∈ 𝓝 w from isOpen_ball.mem_nhds hw) (Eventually.of_forall hm)
    (hi w (sub hw)) (F' := d) dm ?_ (hb.div_const (r/2))
    (ha.mono fun x h y hy => (h y (sub hy)).1.hasDerivAt)).2.differentiableAt
  filter_upwards [ha] with x h y hy
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hp
    (DifferentiableOn.diffContOnCl fun u hu =>
      (h u (small hy (closure_ball_subset_closedBall hu))).1.differentiableWithinAt)
    (fun u hu => (h u (small hy (sphere_subset_closedBall hu))).2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
