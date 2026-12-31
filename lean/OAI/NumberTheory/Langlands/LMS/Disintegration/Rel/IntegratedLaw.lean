module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
public import OAI.Geometry.Langlands.RelativeDisplacement

/-! # Displacement law constant over fibers -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Disintegration.Rel

open Geometry.Langlands Probability.Langlands
open MeasureTheory
variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {d : Disintegration S μ L} {A : Row C} {x y : S A} {f g : (i : Ω) → L i A}

lemma integrated_displacement (hx : d.Rel x f) (hy : d.Rel y g) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ∀ᵐ i ∂μ, displacement (f i) (g i) = ν) :
    displacement x y = ν := by
  refine displacement_eq _ _ ?_ fun s => ?_
  · obtain ⟨i,hi⟩ := hν.exists
    rw [← hi]; exact integrable_displacement ..
  · rw [← (hy.avg_gap (hx.shift s)).integral_eq]
    calc
      _ = ∫ _ : Ω, callPayoff ν s ∂μ := by simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hν] with i hi
        exact hi ▸ callPayoff_displacement _ _ _

end OAI.NumberTheory.Langlands.LMS.Disintegration.Rel
