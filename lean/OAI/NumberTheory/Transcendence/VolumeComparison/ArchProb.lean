module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData

/-!
# More specific instance head for typeclass inference

Use as local instance.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open MeasureTheory PeriodBounds ExactCosts
open scoped EmbeddingLaw

private theorem jointProb {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {B : ConicProfile K} {V} {t : ℝ} (D : Sheet B V t) (v : RPlace) (hv : v ∈ V) :
    IsProbabilityMeasure (D.joint v hv) := by infer_instance

theorem archProb {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {B : ConicProfile K} {V} {t : ℝ} (D : Sheet B V t) (h : none ∈ V) :
    IsProbabilityMeasure (D.joint none h) := jointProb ..

end OAI.NumberTheory.Transcendence.VolumeComparison
