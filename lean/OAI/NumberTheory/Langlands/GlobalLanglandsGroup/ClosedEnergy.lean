module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.EnergyLemmas
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded

/-!
# Closed convex bounds along averages

Our estimate on smooth vectors passes to averages of (tuples of)
translates, since a certain sum-of-energies bound is closed and convex
in the Fréchet topology at fixed level.
-/

open scoped ENNReal
open Set MeasureTheory

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

/-- The integral in a Banach space can be lifted into a Fréchet space
subject to any closed convex estimate, given lifts of the integrand lying
in a common compact set and satisfying that estimate. -/
lemma lift_average {E H X : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (i : E →L[ℝ] H) {f : X → H} (hf : Integrable f μ)
    {k s : Set E} (hk : IsCompact k) (hs : Convex ℝ s) (hc : IsClosed s) (h : k ⊆ s)
    (he : ∀ᵐ x ∂μ, f x ∈ i '' k) :
    ∃ v ∈ s, i v = ∫ x, f x ∂μ := by
  let c := closure (convexHull ℝ k)
  have compact : IsCompact c := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr hk.totallyBounded).closure, isClosed_closure.isComplete⟩
  have image : Convex ℝ (i '' c) :=
    (convex_convexHull ℝ k).closure.linear_image i.toLinearMap
  exact image_mono (closure_minimal (convexHull_min h hs) hc)
    (image.integral_mem (compact.image i.continuous).isClosed
      (he.mono (fun _ hx => image_mono ((subset_convexHull ℝ k).trans subset_closure) hx)) hf)

lemma energy_sublevel {E X ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [SequentialSpace E] [MeasurableSpace X] (μ : Measure X) [Fintype ι]
    (L : ι → X → E →L[ℝ] ℂ) (hL : ∀ i v, Measurable (fun t => L i t v)) (b : ℝ≥0∞) :
    let s := {v | ∑ i, ∫⁻ t, ‖L i t v‖ₑ ^ 2 ∂μ ≤ b}
    IsClosed s ∧ Convex ℝ s := by
  let g v t := ∑ i, ‖L i t v‖ₑ ^ 2
  have hg v : Measurable (g v) :=
    Finset.measurable_fun_sum _ (fun i _ => (hL i v).enorm.pow_const 2)
  have eq (v : E) : ∑ i, ∫⁻ t, ‖L i t v‖ₑ ^ 2 ∂μ = ∫⁻ t, g v t ∂μ :=
    (lintegral_finsetSum Finset.univ (fun i _ => (hL i v).enorm.pow_const 2)).symm
  simp only [eq]
  constructor
  · refine isSeqClosed_iff_isClosed.mp (fun {v x} hv ht => ?_)
    refine lintegral_le_of_tendsto ?_ (fun n => hg (v n)) hv
    exact fun t => tendsto_finsetSum _ (fun i _ =>
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        ((L i t).continuous.continuousAt.tendsto.comp ht).enorm)
  · intro u hu v hv c d hc hd he
    calc
      (∫⁻ t, g (c • u + d • v) t ∂μ)
          ≤ ∫⁻ t, ENNReal.ofReal c * g u t + ENNReal.ofReal d * g v t ∂μ := by
        refine lintegral_mono (fun t => ?_)
        unfold g
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [map_add, map_smul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          ((convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).2
            (mem_univ (L i t u)) (mem_univ (L i t v)) hc hd he)
      _ ≤ ENNReal.ofReal c * b + ENNReal.ofReal d * b := by
        rw [lintegral_add_left ((hg u).const_mul _), lintegral_const_mul _ (hg u),
          lintegral_const_mul _ (hg v)]
        exact add_le_add (mul_le_mul_right hu _) (mul_le_mul_right hv _)
      _ = b := by rw [← add_mul, ← ENNReal.ofReal_add hc hd, he, ENNReal.ofReal_one, one_mul]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
