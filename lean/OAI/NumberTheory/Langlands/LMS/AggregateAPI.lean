module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs

/-!
# Aggregation existence API

Paper 1 realization Q "Aggregation": existence of an aggregation
representing a given collection of random inputs with measurable basic distances
and square-integrable norms.

`[HaveAggregation.{u,v}]` where `Ω : Type v` and `C : Ac.{max u v}`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

universe u v

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]

/-- A collection of random inputs closed under basic operations with square-integrable
pairwise distances. -/
structure AggregateInputs (μ : Measure Ω) (L : Ω → LMS C)
    (P : (A : Row C) → ((i : Ω) → L i A) → Prop) : Prop where
  zero (A) : P A (fun _ => 0)
  shift {A f} : P A f → ∀ t, P A (fun i => shift (f i) t)
  act {A B} (e : Row.Iso A B) {f} : P A f → P B (fun i => (L i).act e (f i))
  sum {A B} (h : Row.Same A B) {f g} : P A f → P B g →
    P h.sum (fun i => (L i).sum h (f i) (g i))
  mul {A B f g} : P A f → P B g → P (A * B) (fun i => (L i).mul (f i) (g i))
  integrable_dist_sq {A f g} : P A f → P A g → Integrable (fun i => dist (f i) (g i) ^ 2) μ

/-- Aggregation existence. Samples need not have convolution. -/
class HaveAggregation : Prop where
  exists_aggregate {C : Ac.{max u v}} [Tensor C] [Rows C]
      {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {L : Ω → LMS C} {P} (h : AggregateInputs μ L P) :
    ∃ (S : LMS C) (d : Disintegration S μ L), ∀ {A f}, P A f → d.Represents f

export HaveAggregation (exists_aggregate)

end OAI.NumberTheory.Langlands.LMS
