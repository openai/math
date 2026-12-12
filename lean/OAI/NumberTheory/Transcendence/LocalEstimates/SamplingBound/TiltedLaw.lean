module

public import OAI.NumberTheory.Transcendence.PeriodBounds.EmbeddingLaw.UniformMeasure

/-!
# The two sampling bounds

Data at a single scale; for use on the space of embeddings with its Haar measure.
Concise interface for downstream use in selection and comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LocalEstimates.SamplingBound

open MeasureTheory Filter
open scoped ENNReal

@[expose] public section

/-- For candidate `j` (may include the choice of starting sheet) and
request `r`, the conditional law has density bounded by D1.
Averaging over the candidates, a better density bound D2 holds up to
a small error δ in mass. -/
structure TiltedLaw {X : Type} [MeasurableSpace X] (shower : Measure X) (Req : Type) where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  D1 : ℝ
  D2 : ℝ
  δ : ℝ
  D1_pos : 0 < D1
  D2_pos : 0 < D2
  δ_pos : 0 < δ
  μ : J → Req → Measure X
  prob (j r) : IsProbabilityMeasure (μ j r)
  good : J → Req → Set X
  good_meas (j r) : MeasurableSet (good j r)
  good_ae (j r) : ∀ᵐ x ∂(μ j r), x ∈ good j r
  strong (j r) : μ j r ≤ ENNReal.ofReal D1 • shower
  weak (r) : ∃ bad : Measure X, bad Set.univ ≤ ENNReal.ofReal δ ∧
    (Fintype.card J : ℝ≥0∞)⁻¹ • (∑ j, μ j r) ≤ ENNReal.ofReal D2 • shower + bad

attribute [instance] TiltedLaw.fin TiltedLaw.ne TiltedLaw.prob

open PeriodBounds.EmbeddingLaw

/-- The success events depend on restrictions to some common number field. -/
def TiltedLaw.Cylinder {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {Req : Type}
    (f : TiltedLaw (shower F) Req) : Prop :=
  ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
    ∀ σ σ' : qbar →+* F, (∀ x ∈ K, σ x = σ' x) →
    ∀ j r, σ ∈ f.good j r → σ' ∈ f.good j r

end

end OAI.NumberTheory.Transcendence.LocalEstimates.SamplingBound
