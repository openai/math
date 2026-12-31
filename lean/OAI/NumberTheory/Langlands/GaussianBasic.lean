module

public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.MeasureTheory.Langlands.MeasureLaw
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Basic tools for real Gaussian laws, MGFs and centered laws
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace Gaussian

open MeasureTheory.Langlands

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- With the original convention that a non-a.e.-measurable map has pushforward
zero, Gaussianity of the pushforward already implies a.e. measurability. -/
lemma gaussian_map_or_zero_iff :
    IsGaussian (mapOrZero X μ) ↔ HasGaussianLaw X μ := by
  by_cases h : AEMeasurable X μ
  · rw [mapOrZero_eq_map h]
    exact ⟨fun g => ⟨h, g⟩, (·.isGaussian_map)⟩
  rw [mapOrZero_eq_zero h]
  constructor
  · intro g
    exact False.elim (IsProbabilityMeasure.ne_zero (0 : Measure ℝ) rfl)
  · exact fun g => (h g.aemeasurable).elim

lemma aemeasurable_of_map (h : HasGaussianLaw X μ) : AEMeasurable X μ :=
  h.aemeasurable

lemma prob_of_map (h : HasGaussianLaw X μ) : IsProbabilityMeasure μ :=
  h.isProbabilityMeasure

lemma map_eq (h : HasGaussianLaw X μ) :
    μ.map X = gaussianReal (∫ ω, X ω ∂μ) (variance X μ).toNNReal := by
  have hm := aemeasurable_of_map h
  exact (h.isGaussian_map.eq_gaussianReal _).trans (by
    rw [variance_id_map hm, integral_map hm measurable_id.aestronglyMeasurable]
    rfl)

lemma mgf_eq (h : HasGaussianLaw X μ) (t : ℝ) :
    mgf X μ t = Real.exp ((∫ ω, X ω ∂μ) * t + variance X μ * t ^ 2 / 2) := by
  rw [mgf_gaussianReal ⟨h.aemeasurable, map_eq h⟩, Real.coe_toNNReal _ (variance_nonneg _ _)]

lemma integrable_exp_of_map (h : HasGaussianLaw X μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have := prob_of_map h
  rw [← mgf_pos_iff, mgf_eq h]
  exact Real.exp_pos _

lemma memLp_of_map (h : HasGaussianLaw X μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp X p μ := by
  change MemLp (id ∘ X) p μ
  rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable (aemeasurable_of_map h),
    map_eq h]
  exact memLp_id_gaussianReal' p hp

lemma map_eq_of_mgf [IsFiniteMeasure μ] (hm : AEMeasurable X μ) {m : ℝ} {v : ℝ≥0}
    (h : ∀ t, mgf X μ t = Real.exp (m * t + v * t ^ 2 / 2)) :
    μ.map X = gaussianReal m v := by
  have eq : mgf id (gaussianReal m v) = mgf X μ := by
    rw [mgf_id_gaussianReal]
    exact (funext h).symm
  have : complexMGF X μ = complexMGF id (gaussianReal m v) :=
    funext fun _ ↦ (eqOn_complexMGF_of_mgf eq (by simp)).symm
  simpa only [Measure.map_id] using Measure.ext_of_complexMGF_eq hm aemeasurable_id this

lemma variance_linear [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (a b : ℝ) :
    variance (fun ω ↦ a * X ω + b * Y ω) μ =
      a ^ 2 * variance X μ + b ^ 2 * variance Y μ + 2 * a * b * covariance X Y μ := by
  rw [variance_fun_add (hX.const_mul _) (hY.const_mul _),
    variance_const_mul, variance_const_mul, covariance_const_mul_left,
    covariance_const_mul_right]
  ring

/-- Joint Gaussianity of a pair from Gaussianity of all linear combinations. -/
lemma of_pair {ρ : Measure (ℝ × ℝ)}
    (h : ∀ a b : ℝ, IsGaussian (ρ.map (fun x ↦ a * x.1 + b * x.2))) :
    IsGaussian ρ := by
  refine isGaussian_of_isGaussian_map (fun L ↦ ?_)
  have eq : ⇑L = fun x ↦ L (1, 0) * x.1 + L (0, 1) * x.2 := by
    ext ⟨a, b⟩
    conv_lhs => rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [eq]
  exact h _ _

lemma map_pair {ρ : Measure (ℝ × ℝ)} (h : IsGaussian ρ) (a b : ℝ) :
    IsGaussian (ρ.map (fun x ↦ a * x.1 + b * x.2)) :=
  isGaussian_map (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)

end Gaussian

end OAI.NumberTheory.Langlands

/-!
## Centered L² laws under scaling and convolution
-/

namespace OAI.NumberTheory.Langlands


namespace IsCenteredL2

variable {μ ν : Measure ℝ}

lemma memLp (h : IsCenteredL2 μ) : MemLp id 2 μ :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr h.integrable_sq

lemma integrable (h : IsCenteredL2 μ) : Integrable id μ := by
  have := h.prob
  exact h.memLp.integrable (by norm_num)

lemma variance_eq (h : IsCenteredL2 μ) :
    variance id μ = ∫ x, x ^ 2 ∂μ :=
  variance_of_integral_eq_zero (by fun_prop) h.mean

lemma of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hi : MemLp X 2 P) (hm : ∫ ω, X ω ∂P = 0) :
    IsCenteredL2 (P.map X) where
  prob := inferInstance
  integrable_sq :=
    (integrable_map_measure (by fun_prop) hi.aemeasurable).mpr hi.integrable_sq
  mean := (integral_map hi.aemeasurable (by fun_prop)).trans hm

lemma scale (h : IsCenteredL2 μ) (a : ℝ) :
    IsCenteredL2 (μ.map (a * ·)) := by
  have := h.prob
  refine .of_map (h.memLp.const_mul _) ?_
  change ∫ x, a * x ∂μ = 0
  rw [integral_const_mul, h.mean, mul_zero]

lemma variance_scale (μ : Measure ℝ) (a : ℝ) :
    variance id (μ.map (a * ·)) = a ^ 2 * variance id μ :=
  (variance_id_map (by fun_prop)).trans (variance_const_mul a id μ)

lemma conv (h : IsCenteredL2 μ) (k : IsCenteredL2 ν) :
    IsCenteredL2 (μ ∗ ν) := by
  have := h.prob
  have := k.prob
  change IsCenteredL2 ((μ.prod ν).map (fun x ↦ x.1 + x.2))
  have ih : MemLp Prod.fst 2 (μ.prod ν) := h.memLp.comp_fst ν
  have ik : MemLp Prod.snd 2 (μ.prod ν) := k.memLp.comp_snd μ
  refine .of_map (ih.add ik) ?_
  rw [integral_add (ih.integrable (by norm_num)) (ik.integrable (by norm_num))]
  simpa [h.mean, k.mean] using
    congrArg₂ (· + ·) (integral_fun_fst (μ := μ) (ν := ν) id)
      (integral_fun_snd (μ := μ) (ν := ν) id)

lemma variance_conv (h : IsCenteredL2 μ) (k : IsCenteredL2 ν) :
    variance id (μ ∗ ν) = variance id μ + variance id ν := by
  have := h.prob
  have := k.prob
  change variance id ((μ.prod ν).map (fun x ↦ x.1 + x.2)) = _
  rw [variance_id_map (by fun_prop)]
  exact variance_add_prod (X := id) (Y := id) h.memLp k.memLp

lemma gaussian (v : ℝ≥0) : IsCenteredL2 (gaussianReal 0 v) where
  prob := inferInstance
  integrable_sq := (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  mean := integral_id_gaussianReal

lemma eq_gaussian (h : IsCenteredL2 μ) (hg : IsGaussian μ) :
    μ = gaussianReal 0 (variance id μ).toNNReal := by
  simpa [h.mean] using hg.eq_gaussianReal μ

end IsCenteredL2

end OAI.NumberTheory.Langlands
