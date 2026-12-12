module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Normally convergent holomorphic series

Derivative convergence by Schwarz's lemma and the series calculus library.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology Metric

section Series

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {α : Type*}

/-- Differentiable summands and a summable majorant on a neighborhood. -/
def NormalSeriesAt (f : α → E → F) (x : E) : Prop :=
  ∃ u : α → ℝ, Summable u ∧
    ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (f i) y ∧ ‖f i y‖ ≤ u i

namespace NormalSeriesAt

variable {f : α → E → F} {x : E}

lemma eventually (h : NormalSeriesAt f x) : ∀ᶠ y in 𝓝 x, NormalSeriesAt f y := by
  obtain ⟨u, hu, h⟩ := h
  exact h.eventually_nhds.mono fun _ hy => ⟨u, hu, hy⟩

lemma derivative_majorant (h : NormalSeriesAt f x) :
    ∃ v : α → ℝ, Summable v ∧ ∀ᶠ y in 𝓝 x, ∀ i,
      DifferentiableAt ℂ (f i) y ∧ ‖fderiv ℂ (f i) y‖ ≤ v i := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨r, hr, hi⟩ := Metric.eventually_nhds_iff.mp h
  have hr' := half_pos hr
  refine ⟨fun i => 2 * u i / (r / 2), (hu.mul_left 2).div_const _, ?_⟩
  filter_upwards [ball_mem_nhds x hr'] with y hy i
  have hi' : ball y (r / 2) ⊆ ball x r := ball_subset_ball' (by rw [mem_ball] at hy; linarith)
  have hy' := hi (hi' (mem_ball_self hr')) i
  refine ⟨hy'.1, Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun z hz => (hi (hi' hz) i).1.differentiableWithinAt) ?_ hr'⟩
  intro z hz
  rw [mem_closedBall, two_mul]
  exact (dist_le_norm_add_norm ..).trans (add_le_add (hi (hi' hz) i).2 hy'.2)

variable [CompleteSpace F]

lemma summable (h : NormalSeriesAt f x) : Summable (fun i => f i x) := by
  obtain ⟨u, hu, h⟩ := h
  exact hu.of_norm_bounded (fun i => (h.self_of_nhds i).2)

lemma hasFDerivAt (h : NormalSeriesAt f x) :
    HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℂ (f i) x) x := by
  obtain ⟨v, hv, hv'⟩ := h.derivative_majorant
  obtain ⟨r, hr, hi⟩ := Metric.eventually_nhds_iff.mp hv'
  exact hasFDerivAt_tsum_of_isPreconnected hv isOpen_ball
    (convex_ball x r).isPreconnected
    (fun i _ hy => (hi hy i).1.hasFDerivAt)
    (fun i _ hy => (hi hy i).2) (mem_ball_self hr) h.summable (mem_ball_self hr)

lemma differentiableAt (h : NormalSeriesAt f x) :
    DifferentiableAt ℂ (fun y => ∑' i, f i y) x :=
  h.hasFDerivAt.differentiableAt

lemma hasSum_fderiv (h : NormalSeriesAt f x) :
    HasSum (fun i => fderiv ℂ (f i) x) (fderiv ℂ (fun y => ∑' i, f i y) x) := by
  rw [h.hasFDerivAt.fderiv]
  obtain ⟨v, hv, hv'⟩ := h.derivative_majorant
  exact (hv.of_norm_bounded (fun i => (hv'.self_of_nhds i).2)).hasSum

lemma hasSum_fderiv_apply (h : NormalSeriesAt f x) (z : E) :
    HasSum (fun i => fderiv ℂ (f i) x z) (fderiv ℂ (fun y => ∑' i, f i y) x z) :=
  (ContinuousLinearMap.apply ℂ F z).hasSum h.hasSum_fderiv

lemma analyticAt [FiniteDimensional ℂ E] (h : NormalSeriesAt f x) :
    AnalyticAt ℂ (fun y => ∑' i, f i y) x :=
  analyticAt_iff.mpr (h.eventually.mono fun _ hy => hy.differentiableAt)

end NormalSeriesAt
end Series

/-! ## Partial derivatives -/

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {x : E}

lemma AnalyticAt.clm_apply {f : E → F →L[𝕜] G} {v : E → F}
    (hf : AnalyticAt 𝕜 f x) (hv : AnalyticAt 𝕜 v x) :
    AnalyticAt 𝕜 (fun y => f y (v y)) x :=
  ((ContinuousLinearMap.apply 𝕜 (E := F) G).analyticAt_bilinear _).comp (hv.prod hf)

lemma fderiv_snd_eq {f : E → F → G} {y : F}
    (hf : DifferentiableAt 𝕜 (Function.uncurry f) (x, y)) :
    fderiv 𝕜 (f x) y =
      (fderiv 𝕜 (Function.uncurry f) (x, y)).comp (ContinuousLinearMap.inr 𝕜 E F) := by
  have hi : HasFDerivAt (fun z => (x, z)) (ContinuousLinearMap.inr 𝕜 E F) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact (HasFDerivAt.comp y hf.hasFDerivAt hi).fderiv

lemma analyticAt_fderiv_snd_uncurry [CompleteSpace G] {f : E → F → G} {p : E × F}
    (hf : AnalyticAt 𝕜 (Function.uncurry f) p) :
    AnalyticAt 𝕜 (fun q : E × F => fderiv 𝕜 (f q.1) q.2) p := by
  let L := (ContinuousLinearMap.compL 𝕜 F (E × F) G).flip (ContinuousLinearMap.inr 𝕜 E F)
  refine ((L.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with q hq
  exact (fderiv_snd_eq (x := q.1) (y := q.2) hq.differentiableAt).symm

lemma analyticAt_fderiv_snd [CompleteSpace G] {f : E → F → G} {y : F}
    (hf : AnalyticAt 𝕜 (Function.uncurry f) (x, y)) :
    AnalyticAt 𝕜 (fun a => fderiv 𝕜 (f a) y) x :=
  (analyticAt_fderiv_snd_uncurry hf).comp (f := fun a => (a, y))
    (analyticAt_id.prod analyticAt_const)

end OAI.NumberTheory.Transcendence.Analytic
