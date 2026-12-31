module

public import OAI.NumberTheory.Langlands.MulHaar
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Additive and multiplicative Haar

Given the additive Haar Jacobian under field scalars, identify additive Haar
with multiplicative Haar times the modulus up to a positive constant.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped NNReal ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

theorem addHaar_comap_map : (μ.comap (Units.val : Kˣ → K)).map Units.val = μ := by
  have hf : MeasurableEmbedding (Units.val : Kˣ → K) :=
    Units.isOpenEmbedding_val.measurableEmbedding
  rw [hf.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  have h : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h] with x hx using ⟨Units.mk0 _ hx, rfl⟩

variable (ν : Measure Kˣ) [ν.IsHaarMeasure]
  (hμ : ∀ x : Kˣ, μ.map (x.val * ·) = (modulus K x)⁻¹ • μ)

include hμ in
private lemma comap_mul (x : Kˣ) :
    (μ.comap (Units.val : Kˣ → K)).map (x * ·) = (modulus K x)⁻¹ • μ.comap Units.val := by
  have hf : MeasurableEmbedding (Units.val : Kˣ → K) :=
    Units.isOpenEmbedding_val.measurableEmbedding
  apply hf.map_injective
  rw [Measure.map_smul _ hf.measurable.aemeasurable, Measure.map_map hf.measurable (by fun_prop),
    show Units.val ∘ (x * ·) = (x.val * ·) ∘ Units.val from rfl,
    ← Measure.map_map (by fun_prop) hf.measurable, addHaar_comap_map, hμ]

private lemma wd_map {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞} {t : X → X}
    (hf : Measurable f) (ht : Measurable t) :
    (μ.withDensity (f ∘ t)).map t = (μ.map t).withDensity f := by
  ext s hs
  rw [Measure.map_apply ht hs, withDensity_apply _ (ht hs), withDensity_apply _ hs,
    setLIntegral_map hs hf ht]
  rfl

include hμ in
theorem exists_addHaar_eq_smul :
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • ((ν.withDensity fun x => (modulus K x : ℝ≥0∞)).map Units.val) := by
  let σ := μ.comap (Units.val : Kˣ → K)
  have : IsLocallyFiniteMeasure σ := ⟨fun x => by
    obtain ⟨s, hxs, hs⟩ := exists_compact_mem_nhds x
    refine ⟨s, hs, ?_⟩
    dsimp only [σ]
    rw [Units.isOpenEmbedding_val.measurableEmbedding.comap_apply]
    exact (hxs.image Units.continuous_val).measure_lt_top⟩
  let m (x : Kˣ) := modulus K x
  have mn (x) : m x ≠ 0 := ((Units.isUnit x).map (modulus K)).ne_zero
  have cm : Continuous m := (continuous_modulus K).comp Units.continuous_val
  let d (x : Kˣ) : ℝ≥0∞ := ↑((m x)⁻¹ : ℝ≥0)
  have cd : Continuous fun x => (m x)⁻¹ := cm.inv₀ mn
  have md : Measurable d := (ENNReal.continuous_coe.comp cd).measurable
  have : IsLocallyFiniteMeasure (σ.withDensity d) :=
    IsLocallyFiniteMeasure.withDensity_coe cd
  have : (σ.withDensity d).IsMulLeftInvariant := by
    constructor
    intro x
    have e : ((m x : ℝ≥0∞) • d) ∘ (x * ·) = d := by
      ext1 y
      change (m x : ℝ≥0∞) * ↑((m (x * y))⁻¹) = _
      dsimp only [m, d]
      rw [← ENNReal.coe_mul, Units.val_mul, map_mul, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (mn x), one_mul]
    have es : σ.map (x * ·) = (↑((m x)⁻¹) : ℝ≥0∞) • σ := comap_mul μ hμ x
    have mh : Measurable ((m x : ℝ≥0∞) • d) := md.const_smul _
    conv_lhs => rw [← e, wd_map σ mh (by fun_prop)]
    rw [es, withDensity_smul _ md, withDensity_smul_measure, smul_smul,
      ← ENNReal.coe_mul, mul_inv_cancel₀ (mn x), ENNReal.coe_one, one_smul]
  have e := Measure.isMulLeftInvariant_eq_smul (σ.withDensity d) ν
  let c := (σ.withDensity d).haarScalarFactor ν
  let f (x : Kˣ) := (m x : ℝ≥0∞)
  have mf : Measurable f := (ENNReal.continuous_coe.comp cm).measurable
  have he : μ = c • ((ν.withDensity f).map Units.val) := by
    change _ = (c : ℝ≥0∞) • ((ν.withDensity f).map Units.val)
    change _ = (c : ℝ≥0∞) • ν at e
    have df : d * f = fun _ => 1 := by
      ext1 x
      simp only [Pi.mul_apply, d, f, ← ENNReal.coe_mul, inv_mul_cancel₀ (mn x), ENNReal.coe_one]
    rw [← Measure.map_smul _ Units.continuous_val.measurable.aemeasurable,
      ← withDensity_smul_measure, ← e, ← withDensity_mul σ md mf,
      df, withDensity_const, one_smul]
    exact (addHaar_comap_map μ).symm
  refine ⟨c, pos_iff_ne_zero.mpr fun h => ?_, he⟩
  rw [h, zero_smul] at he
  exact NeZero.ne μ he

end OAI.NumberTheory.Langlands
