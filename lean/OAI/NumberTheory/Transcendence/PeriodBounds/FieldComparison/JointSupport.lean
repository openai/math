module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion

/-!
### A refinement

One may choose the price laws so that even every price in conditional support, at *any*
embedding, gives a point of joint support. One charge at a time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

/-- Second clause of `CompatibleLocalPrices`, also with joint support of fiber samples. -/
def PriceUltralimit : Prop :=
  ∀ (F : Fields), Exhausts F → ∀ (P : ∀ n, Prices (F.K n)) (U : Ultrafilter ℕ),
    (U : Filter ℕ) ≤ atTop →
      ∃ R : Roof qbar Set.univ, BenchLimit F U (fun n => (P n).bench) R.bench ∧
        (∀ (t : ℝ) (ht : 0 < t) (v) (q : Probe v),
          Tendsto (fun n => q.stage F ((P n).portion t ht)) U (𝓝 (q.cloud (R.sheet t ht)))) ∧
        (∀ t ht v,
          -- Topology of pointwise convergence; same as Sight.pointwise.
          letI : TopologicalSpace (qbar →+* completedAt v) :=
            .induced (fun σ => ⇑σ) inferInstance
          ∀ σ W, W ∈ ((R.sheet t ht).law v trivial σ).support →
            (σ, W) ∈ ((R.sheet t ht).joint v trivial).support)

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
