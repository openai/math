module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Finite measure blends. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky


variable {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]

def blend (s : Finset ι) (w : ι → ℝ) (μ : ι → Measure X) : Measure X :=
  ∑ i ∈ s, ENNReal.ofReal (w i) • μ i

structure Weighs (s : Finset ι) (w : ι → ℝ) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  sum : ∑ i ∈ s, w i = 1

variable {s : Finset ι} {w : ι → ℝ} {μ : ι → Measure X}

lemma blend_ae {p : X → Prop} (h : ∀ i ∈ s, 0 < w i → ∀ᵐ x ∂μ i, p x) :
    ∀ᵐ x ∂(blend s w μ), p x := by
  rw [ae_iff, blend, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Measure.smul_apply]
  rcases le_or_gt (w i) 0 with hw | hw
  · simp [hw]
  · rw [ae_iff.mp (h i hi hw), smul_zero]

namespace Weighs

lemma ennsum (h : Weighs s w) : ∑ i ∈ s, ENNReal.ofReal (w i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg h.nonneg, h.sum, ENNReal.ofReal_one]

lemma prob (h : Weighs s w) (hμ : ∀ i ∈ s, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (blend s w μ) where
  measure_univ := by
    rw [blend, Measure.finsetSum_apply, ← h.ennsum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Measure.smul_apply, (hμ i hi).measure_univ, smul_eq_mul, mul_one]

lemma map (h : Weighs s w) {f : X → Y} {ν : Measure Y}
    (hf : Measurable f) (hm : ∀ i ∈ s, (μ i).map f = ν) :
    (blend s w μ).map f = ν := by
  ext t ht
  rw [Measure.map_apply hf ht, blend, Measure.finsetSum_apply]
  refine (Finset.sum_congr rfl (g := fun i => ENNReal.ofReal (w i) * ν t) ?_).trans ?_
  · exact fun i hi => by rw [Measure.smul_apply, ← Measure.map_apply hf ht, hm i hi, smul_eq_mul]
  · rw [← Finset.sum_mul, h.ennsum, one_mul]

lemma integral (h : Weighs s w) {f : X → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(blend s w μ) = ∑ i ∈ s, w i * ∫ x, f x ∂μ i := by
  rw [blend, integral_finsetSum_measure
    (fun i hi => (hf i hi).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (h.nonneg i hi), smul_eq_mul]

end Weighs
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
