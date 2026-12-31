module

public import OAI.NumberTheory.Langlands.TimeGroup.Lambda
public import OAI.NumberTheory.Langlands.TimeGroup.Open
public import OAI.NumberTheory.Langlands.FiniteOffOne
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weighting contact intensity -/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory
open scoped ENNReal

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  (Ω : Measure (TimeGroup G))

private theorem measurable_weight :
    Measurable fun z : TimeGroup G => ENNReal.ofReal (Real.exp (z.1.toAdd / 2)) :=
  have : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  this.div_const 2 |>.exp |>.ennreal_ofReal

theorem ae_lambda : ae (lambda Ω) = ae Ω := by
  apply le_antisymm (withDensity_absolutelyContinuous .. |>.ae_le)
  exact (withDensity_absolutelyContinuous' measurable_weight.aemeasurable
    (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).ae_le

theorem integral_lambda {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TimeGroup G → E) :
    ∫ z, f z ∂lambda Ω = ∫ z, Real.exp (z.1.toAdd / 2) • f z ∂Ω := by
  rw [lambda, integral_withDensity_eq_integral_toReal_smul measurable_weight
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integrable_lambda {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TimeGroup G → E} :
    Integrable f (lambda Ω) ↔ Integrable (fun z ↦ Real.exp (z.1.toAdd / 2) • f z) Ω := by
  rw [lambda, integrable_withDensity_iff_integrable_smul' measurable_weight
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem lambda_restrict {s : Set (TimeGroup G)} (hs : MeasurableSet s) :
    lambda (Ω.restrict s) = (lambda Ω).restrict s :=
  (restrict_withDensity hs _).symm

theorem lambda_smul (c : ℝ≥0∞) : lambda (c • Ω) = c • lambda Ω :=
  withDensity_smul_measure ..

theorem lambda_nsmul (n : ℕ) : lambda (n • Ω) = n • lambda Ω := by
  simpa only [Nat.cast_smul_eq_nsmul] using lambda_smul Ω (n : ℝ≥0∞)

variable [TopologicalSpace G] [BorelSpace G]
  [TopologicalSpace H] [BorelSpace H]

theorem _root_.OAI.NumberTheory.Langlands.FiniteOffOne.lambda [One G] [T2Space G] {μ : Measure (TimeGroup G)}
    (h : FiniteOffOne μ) : FiniteOffOne (lambda μ) where
  zero := withDensity_absolutelyContinuous _ _ h.zero
  lt_top {s} hs h₁ := by
    rw [← Measure.restrict_apply_self, ← lambda_restrict _ hs.measurableSet]
    let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr (h.lt_top hs h₁).ne
    have : IsLocallyFiniteMeasure (TimeGroup.lambda (μ.restrict s)) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
    exact hs.measure_lt_top

theorem lambda_map [Monoid G] [Monoid H] (f : G →ₜ* H) :
    lambda (Ω.map (map f)) = (lambda Ω).map (map f) := by
  have hm : Measurable (map f) := (map f).continuous.measurable
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold lambda
  rw [withDensity_apply _ hs, withDensity_apply _ (hm hs),
      setLIntegral_map hs measurable_weight hm]
  rfl

theorem lambda_mapOffOne [Monoid G] [Monoid H] [T2Space H] (f : G →ₜ* H) :
    lambda (mapOffOne (map f) Ω) = mapOffOne (map f) (lambda Ω) := by
  have hm : Measurable (map f) := (map f).continuous.measurable
  rw [mapOffOne_eq_restrict_map hm.aemeasurable, mapOffOne_eq_restrict_map hm.aemeasurable,
    lambda_restrict _ (measurableSet_singleton _).compl, lambda_map]

theorem lambda_subMeasure [Group G] (H : OpenSubgroup G) :
    lambda (subMeasure H Ω) = subMeasure H (lambda Ω) := by
  rw [subMeasure, subMeasure, lambda_nsmul]
  congr 1
  have h := measurableEmbedding_incl H
  apply h.map_injective
  rw [h.map_comap]
  have E (ν : Measure (TimeGroup H)) :
      lambda (ν.map (incl H)) = (lambda ν).map (incl H) := lambda_map ..
  rw [← E, h.map_comap, lambda_restrict Ω h.measurableSet_range]

end OAI.NumberTheory.Langlands.TimeGroup
