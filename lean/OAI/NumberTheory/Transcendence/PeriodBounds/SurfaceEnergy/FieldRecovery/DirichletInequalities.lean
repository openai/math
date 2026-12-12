module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields

/-!
# Two scalar Dirichlet inequalities
For *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

/-- Inputs: MetricVelocity scalar formula and basic contraction. -/
class Tune : Prop where
  diff {U : Set ℂ} (hu : IsOpen U) {f : ℂ → ℝ} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ f z
  formula {f : ℂ → ℝ} {z} (hf : DifferentiableAt ℝ f z) (g : ℂ → Op) :
    dirichlet g f z = ‖(fderiv ℝ f z).comp (g z).inverse‖ ^ 2 / 2 * |(g z).det|
  area {f : ℂ → ℝ} {z} (hf : DifferentiableAt ℝ f z) : mapJac f z = 0
  contract {U : Set ℂ} (hu : IsOpen U) {u v : ℂ → ℝ}
      (hf : LocallyLipschitzOn U u) (hg : LocallyLipschitzOn U v)
      (h : ∀ x ∈ U, ∀ y ∈ U, dist (u x) (u y) ≤ dist (v x) (v y)) :
    dirichlet 1 u ≤ᵐ[volume.restrict U] dirichlet 1 v

variable [Tune]

omit [Tune] in
private lemma rotate {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (a : ℝ) :
    ‖Real.cos a • v + -Real.sin a • w‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  have h : |Real.sin a| ^ 2 + |Real.cos a| ^ 2 = 1 := by
    rw [sq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  linear_combination
    (‖v‖ ^ 2 + ‖w‖ ^ 2) * h + sq_nonneg (|Real.cos a| * ‖w‖ - |Real.sin a| * ‖v‖)

theorem twist {d θ r : ℂ → ℝ} {z} (hd : DifferentiableAt ℝ d z)
    (ht : DifferentiableAt ℝ θ z)
    (hr : r =ᶠ[𝓝 z] fun x => Real.cos (2 * θ x) * d x)
    (g : ℂ → Op) :
    dirichlet g r z ≤ dirichlet g d z + d z ^ 2 * 4 * dirichlet g θ z := by
  have h := (((ht.hasFDerivAt.const_mul (2:ℝ)).cos).mul hd.hasFDerivAt).congr_of_eventuallyEq hr
  rw [Tune.formula h.differentiableAt, Tune.formula hd, Tune.formula ht, h.fderiv]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
  rw [smul_comm (d z)]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (rotate ..) (by norm_num)) (abs_nonneg _)).trans_eq ?_
  rw [← mul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem twist_ae {U : Set ℂ} (hu : IsOpen U)
    {d θ r : ℂ → ℝ} (hd : LocallyLipschitzOn U d) (ht : LocallyLipschitzOn U θ)
    (hr : ∀ z ∈ U, r z = (1 - 2 * Real.sin (θ z) ^ 2) * d z) (g : ℂ → Op) :
    ∀ᵐ z ∂volume.restrict U,
      dirichlet g r z ≤ dirichlet g d z + d z ^ 2 * 4 * dirichlet g θ z := by
  filter_upwards [Tune.diff hu hd, Tune.diff hu ht, ae_restrict_mem hu.measurableSet]
    with z dz tz hz
  apply twist dz tz
  filter_upwards [hu.mem_nhds hz] with x hx
  rw [hr x hx, Real.cos_two_mul']
  linear_combination -d x * Real.sin_sq_add_cos_sq (θ x)

theorem twist_energy {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K)
    (hm : volume.restrict K ≤ volume.restrict U)
    {d θ r : ℂ → ℝ} (hd : LocallyLipschitzOn U d) (ht : LocallyLipschitzOn U θ)
    (hr : ∀ z ∈ U, r z = (1 - 2 * Real.sin (θ z) ^ 2) * d z)
    (hc : ContinuousOn d K)
    {g : ℂ → Op} (id : IntegrableOn (dirichlet g d) K)
    (it : IntegrableOn (dirichlet g θ) K) (ir : IntegrableOn (dirichlet g r) K) :
    (energy g r K - energy g d K) / 2 ≤ ∫ z in K, d z ^ 2 * 2 * dirichlet g θ z := by
  rw [energy, energy, ← integral_sub ir id, ← integral_div]
  refine integral_mono_ae ((ir.sub id).div_const _)
    (IntegrableOn.continuousOn_mul ((hc.pow 2).mul continuousOn_const) it hk) (ae_mono hm ?_)
  filter_upwards [twist_ae hu hd ht hr g] with z h
  change (dirichlet g r z - dirichlet g d z) / 2 ≤ _
  linear_combination h/2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
