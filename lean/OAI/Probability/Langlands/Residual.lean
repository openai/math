module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Residual Gaussian exponential tail bound

For both upper and lower real mesh: upper bound threshold mass with auxiliary event
by exponentially tilted mass of that event (lower bounds via complementary event).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace OAI.Probability.Langlands

lemma gaussianReal_tail_exp {W : ℝ≥0} (h : 0 < W) (t : ℝ) :
    (gaussianReal 0 W).real (Ici t) ≤ exp (W/2-t) / √(2*π*W) := by
  have hW : 0 < (W:ℝ) := by positivity
  rw [measureReal_def, gaussianReal_apply_eq_integral _ h.ne', ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _)), integral_Ici_eq_integral_Ioi]
  calc
    _ ≤ ∫ x in Ioi t, ((√(2*π*W))⁻¹ * exp (W/2)) * exp (-x) := by
      refine integral_mono (integrable_gaussianPDFReal _ _).integrableOn
        (Integrable.const_mul (integrableOn_exp_neg_Ioi _) _) fun x => ?_
      simp only [gaussianPDFReal_def, sub_zero, mul_assoc, ← exp_add]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x-W)]
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_Ioi, sub_eq_add_neg, exp_add]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0} {X : Ω → ℝ}

lemma gaussianReal_residual_event {ν : Measure Ω} [IsFiniteMeasure ν]
    (hW : 0 < W) (hX : Measurable X) {a : ℝ}
    (hν : μ.withDensity (fun x => ENNReal.ofReal (exp (X x-a))) = ν)
    {S : Set Ω} (hS : MeasurableSet S) (t : ℝ) :
    (μ.prod (gaussianReal 0 W)).real {z | t ≤ X z.1 + z.2 ∧ z.1 ∈ S} ≤
      exp (W/2+a-t) / √(2*π*W) * ν.real S := by
  apply ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal (μ := ν), ← hν,
    withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_const_mul _ (by fun_prop)]
  refine ENNReal.ofReal_toReal_le.trans ?_
  rw [Measure.prod_apply]
  swap
  · exact (measurableSet_le measurable_const
    ((hX.comp measurable_fst).add measurable_snd)).inter (measurable_fst hS)
  refine lintegral_mono fun x => ?_
  dsimp only
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity),
      div_mul_eq_mul_div, ← exp_add,
      show (W:ℝ)/2+a-t+(X x-a) = W/2-(t-X x) by ring]
    refine le_trans (measure_mono (t := Ici (t-X x)) ?_) ?_
    · exact fun y hy => sub_le_iff_le_add'.mpr hy.1
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (gaussianReal_tail_exp hW _)
  · simp [preimage, hx]

lemma gaussianReal_residual_conv {ρ : Measure ℝ} (hW : 0 < W) {a : ℝ}
    (h : Integrable (fun x => exp (x-a)) ρ) (t : ℝ) :
    (ρ.conv (gaussianReal 0 W)).real (Ici t) ≤
      exp (W/2+a-t) / √(2*π*W) * ∫ x, exp (x-a) ∂ρ := by
  let ν := ρ.withDensity fun x => ENNReal.ofReal (exp (x-a))
  have hv : ν univ = ENNReal.ofReal (∫ x, exp (x-a) ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h (.of_forall fun x => exp_nonneg _)]
    simp [ν, withDensity_apply]
  have : IsFiniteMeasure ν := ⟨by rw [hv]; simp⟩
  have hv' : ν.real univ = _ := (congrArg ENNReal.toReal hv).trans
    (ENNReal.toReal_ofReal (integral_nonneg fun x => exp_nonneg _))
  rw [← hv', Measure.conv, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici]
  simpa [measureReal_def, preimage] using gaussianReal_residual_event
    (μ := ρ) (ν := ν) (a := a) hW measurable_id rfl .univ t

end OAI.Probability.Langlands
