module

public import OAI.NumberTheory.Langlands.GaussianBasic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Centered Gaussian pairs
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace GaussianPair

variable {μ : Measure (ℝ × ℝ)} {v w c : ℝ}

lemma prob (h : GaussianPair μ v w c) : IsProbabilityMeasure μ := by
  have := h.gaussian
  infer_instance

lemma v_nonneg (h : GaussianPair μ v w c) : 0 ≤ v := by
  rw [← h.sq_fst]
  exact integral_nonneg fun _ ↦ sq_nonneg _

lemma w_nonneg (h : GaussianPair μ v w c) : 0 ≤ w := by
  rw [← h.sq_snd]
  exact integral_nonneg fun _ ↦ sq_nonneg _

lemma swap (h : GaussianPair μ v w c) :
    GaussianPair (μ.map Prod.swap) w v c := by
  have := h.gaussian
  constructor
  · exact isGaussian_map_equiv (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  · rw [integral_map (by fun_prop) (by fun_prop)]; exact h.mean_snd
  · rw [integral_map (by fun_prop) (by fun_prop)]; exact h.mean_fst
  · rw [integral_map (by fun_prop) (by fun_prop)]; exact h.sq_snd
  · rw [integral_map (by fun_prop) (by fun_prop)]; exact h.sq_fst
  · rw [integral_map (by fun_prop) (by fun_prop), ← h.cross]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

lemma variance_fst (h : GaussianPair μ v w c) : variance Prod.fst μ = v :=
  (variance_of_integral_eq_zero (by fun_prop) h.mean_fst).trans h.sq_fst

lemma variance_snd (h : GaussianPair μ v w c) : variance Prod.snd μ = w :=
  (variance_of_integral_eq_zero (by fun_prop) h.mean_snd).trans h.sq_snd

lemma memLp_fst (h : GaussianPair μ v w c) : MemLp Prod.fst 2 μ := by
  have := h.gaussian
  exact IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)

lemma memLp_snd (h : GaussianPair μ v w c) : MemLp Prod.snd 2 μ := by
  have := h.gaussian
  exact IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)

lemma covariance_eq (h : GaussianPair μ v w c) : covariance Prod.fst Prod.snd μ = c := by
  have := h.prob
  rw [covariance_eq_sub h.memLp_fst h.memLp_snd, h.mean_fst, zero_mul, sub_zero]
  exact h.cross

lemma integrable_fst (h : GaussianPair μ v w c) : Integrable Prod.fst μ := by
  have := h.prob
  exact h.memLp_fst.integrable (by norm_num)

lemma integrable_snd (h : GaussianPair μ v w c) : Integrable Prod.snd μ := by
  have := h.prob
  exact h.memLp_snd.integrable (by norm_num)

lemma mean_linear (h : GaussianPair μ v w c) (a b : ℝ) :
    ∫ x, a * x.1 + b * x.2 ∂μ = 0 := by
  rw [integral_add (h.integrable_fst.const_mul _) (h.integrable_snd.const_mul _),
    integral_const_mul, integral_const_mul, h.mean_fst, h.mean_snd]
  ring

lemma variance_linear (h : GaussianPair μ v w c) (a b : ℝ) :
    variance (fun x ↦ a * x.1 + b * x.2) μ =
      a ^ 2 * v + b ^ 2 * w + 2 * a * b * c := by
  have := h.prob
  rw [Gaussian.variance_linear h.memLp_fst h.memLp_snd, h.variance_fst, h.variance_snd,
    h.covariance_eq]

lemma quadratic_nonneg (h : GaussianPair μ v w c) (a b : ℝ) :
    0 ≤ a ^ 2 * v + b ^ 2 * w + 2 * a * b * c := by
  rw [← h.variance_linear]
  exact variance_nonneg _ _

private lemma hasGaussianLaw_linear (h : GaussianPair μ v w c) (a b : ℝ) :
    HasGaussianLaw (fun x : ℝ × ℝ => a * x.1 + b * x.2) μ :=
  ⟨by fun_prop, Gaussian.map_pair h.gaussian a b⟩

lemma map_linear (h : GaussianPair μ v w c) (a b : ℝ) :
    μ.map (fun x ↦ a * x.1 + b * x.2) =
      gaussianReal 0 (a ^ 2 * v + b ^ 2 * w + 2 * a * b * c).toNNReal := by
  rw [Gaussian.map_eq (h.hasGaussianLaw_linear a b), h.mean_linear, h.variance_linear]

lemma map_fst (h : GaussianPair μ v w c) : μ.map Prod.fst = gaussianReal 0 v.toNNReal := by
  simpa using h.map_linear 1 0

lemma map_snd (h : GaussianPair μ v w c) : μ.map Prod.snd = gaussianReal 0 w.toNNReal := by
  simpa using h.map_linear 0 1

lemma mgf (h : GaussianPair μ v w c) (a b : ℝ) :
    ∫ x, Real.exp (a * x.1 + b * x.2) ∂μ =
      Real.exp ((a ^ 2 * v + b ^ 2 * w + 2 * a * b * c) / 2) := by
  simpa [ProbabilityTheory.mgf, h.mean_linear, h.variance_linear] using
    Gaussian.mgf_eq (h.hasGaussianLaw_linear a b) 1

lemma integrable_exp (h : GaussianPair μ v w c) (a b : ℝ) :
    Integrable (fun x ↦ Real.exp (a * x.1 + b * x.2)) μ := by
  simpa only [one_mul] using Gaussian.integrable_exp_of_map (h.hasGaussianLaw_linear a b) 1

lemma cross_sq_le (h : GaussianPair μ v w c) : c ^ 2 ≤ v * w := by
  have d : discrim v (2 * c) w ≤ 0 := by
    refine discrim_le_zero fun x ↦ ?_
    linarith [h.quadratic_nonneg x 1]
  unfold discrim at d
  linarith

lemma abs_cross_le (h : GaussianPair μ v w c) : |c| ≤ √v * √w := by
  rw [← Real.sqrt_mul h.v_nonneg, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h.cross_sq_le

end GaussianPair

end OAI.NumberTheory.Langlands

/-!
## Exponential tilting of a Gaussian pair
-/

namespace OAI.NumberTheory.Langlands


namespace GaussianPair

variable {μ : Measure (ℝ × ℝ)} {v w c : ℝ}

/-- Under exponential tilt by `aX + bY`, the law of any linear statistic is still
Gaussian, same variance, with mean shifted by the covariance. -/
lemma tilted_map_linear (h : GaussianPair μ v w c) (a b r s : ℝ) :
    (μ.tilted (fun x ↦ a * x.1 + b * x.2)).map (fun x ↦ r * x.1 + s * x.2) =
      gaussianReal (r * (a * v + b * c) + s * (a * c + b * w))
        (r ^ 2 * v + s ^ 2 * w + 2 * r * s * c).toNNReal := by
  refine Gaussian.map_eq_of_mgf (by fun_prop) (fun t ↦ ?_)
  rw [ProbabilityTheory.mgf, integral_exp_tilted _ (fun x : ℝ × ℝ ↦ t * (r * x.1 + s * x.2))]
  have eq : (fun x : ℝ × ℝ ↦ a * x.1 + b * x.2) + (fun x : ℝ × ℝ ↦ t * (r * x.1 + s * x.2)) =
      fun x ↦ (a + t * r) * x.1 + (b + t * s) * x.2 := by
    ext; simp only [Pi.add_apply]; ring
  rw [eq, h.mgf, h.mgf, ← Real.exp_sub, Real.coe_toNNReal _ (h.quadratic_nonneg _ _)]
  congr 1
  ring

lemma tilted_map_snd (h : GaussianPair μ v w c) (a b : ℝ) :
    (μ.tilted (fun x ↦ a * x.1 + b * x.2)).map Prod.snd =
      gaussianReal (a * c + b * w) w.toNNReal := by
  simpa using h.tilted_map_linear a b 0 1

lemma tilted_map_fst (h : GaussianPair μ v w c) (a b : ℝ) :
    (μ.tilted (fun x ↦ a * x.1 + b * x.2)).map Prod.fst =
      gaussianReal (a * v + b * c) v.toNNReal := by
  simpa using h.tilted_map_linear a b 1 0

lemma isGaussian_tilted (h : GaussianPair μ v w c) (a b : ℝ) :
    IsGaussian (μ.tilted (fun x ↦ a * x.1 + b * x.2)) := by
  refine Gaussian.of_pair fun r s ↦ ?_
  rw [h.tilted_map_linear]
  infer_instance

end GaussianPair

end OAI.NumberTheory.Langlands

/-!
## Threshold moment for a centered Gaussian pair

The P1 manuscript uses Gaussian regression. Here we differentiate a
tilted Gaussian tail: at zero the derivative is precisely the threshold
moment.
-/

namespace OAI.NumberTheory.Langlands


namespace Gaussian

lemma hasDerivAt_mgf_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hint : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ) :
    HasDerivAt (mgf Y μ) (∫ ω, Y ω ∂μ) 0 := by
  have he : integrableExpSet Y μ = Set.univ := Set.eq_univ_of_forall hint
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by simp [he]
  simpa using hasDerivAt_mgf h0

/-- The derivative at zero of a set's probability under an exponential
tilt with centered score `Y` is the integral of `Y` on that set. -/
lemma hasDerivAt_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ)
    (hm : ∫ ω, Y ω ∂μ = 0) (S : Set Ω) :
    HasDerivAt (fun t ↦ (μ.tilted (fun ω ↦ t * Y ω)).real S) (∫ ω in S, Y ω ∂μ) 0 := by
  have eq : (fun t ↦ (μ.tilted (fun ω ↦ t * Y ω)).real S) =
      (mgf Y (μ.restrict S) / mgf Y μ) := by
    ext t
    rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div,
      ENNReal.toReal_ofReal]
    · rfl
    · exact div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [eq]
  have h0 : mgf Y μ 0 = 1 := by simp
  have h1 : HasDerivAt (mgf Y (μ.restrict S)) (∫ ω in S, Y ω ∂μ) 0 :=
    hasDerivAt_mgf_zero (fun t ↦ (hint t).restrict)
  simpa [hm, h0] using h1.div (hasDerivAt_mgf_zero hint) (by simp [h0])

lemma hasDerivAt_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (fun t ↦ (gaussianReal m v).real (Set.Ici t)) (-gaussianPDFReal m v s) s := by
  let f := gaussianPDFReal m v
  have hi : Integrable f volume := integrable_gaussianPDFReal _ _
  have eq : (fun t ↦ (gaussianReal m v).real (Set.Ici t)) =
      fun t ↦ (∫ x in t..s, f x) + ∫ x in Set.Ioi s, f x := by
    ext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hv,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v)),
      integral_Ici_eq_integral_Ioi,
      ← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [eq]
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_left hi.intervalIntegrable
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

end Gaussian

/-- Threshold moment for a centered Gaussian pair. -/
lemma GaussianPair.threshold {μ : Measure (ℝ × ℝ)} {v w c : ℝ}
    (h : GaussianPair μ v w c) (s : ℝ) :
    ∫ x in {x | s ≤ x.1}, x.2 ∂μ = gaussianPDFReal 0 v.toNNReal s * c := by
  have := h.prob
  have d := Gaussian.hasDerivAt_tilted
    (fun t ↦ by simpa using h.integrable_exp 0 t) h.mean_snd {x | s ≤ x.1}
  have eq : (fun t ↦ (μ.tilted (fun x ↦ t * x.2)).real {x | s ≤ x.1}) =
      fun t ↦ (gaussianReal 0 v.toNNReal).real (Set.Ici (s - t * c)) := by
    ext t
    have he : (μ.tilted (fun x ↦ t * x.2)).map Prod.fst =
        (gaussianReal 0 v.toNNReal).map (· + t * c) := by
      rw [gaussianReal_map_add_const]
      simpa using h.tilted_map_fst 0 t
    change Measure.real _ (Prod.fst ⁻¹' Set.Ici s) = _
    rw [measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Ici,
      he, Measure.map_apply (by fun_prop) measurableSet_Ici,
      show (· + t * c) ⁻¹' Set.Ici s = Set.Ici (s - t * c) by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, sub_le_iff_le_add]]
    rfl
  rw [eq] at d
  apply d.unique
  rcases h.v_nonneg.eq_or_lt with e | hv
  · have : c = 0 := by simpa [← e] using h.abs_cross_le
    simp [this]
    exact hasDerivAt_const _ _
  · have hd : HasDerivAt (fun t ↦ s - t * c) (-c) 0 := by
      simpa using ((hasDerivAt_id' 0).mul_const c).const_sub s
    simpa [Function.comp_def] using
      (Gaussian.hasDerivAt_tail 0 (Real.toNNReal_pos.mpr hv).ne' _).comp 0 hd

end OAI.NumberTheory.Langlands
