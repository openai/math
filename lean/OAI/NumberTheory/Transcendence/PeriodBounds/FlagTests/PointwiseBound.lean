module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemperatureComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPrices

/-!
# Guaranteeing the pointwise upper condition

In particular for taking any local prices (in support).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts Arith Tensor OAI.NumberTheory.Transcendence.Schanuel Presentation Filter

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

/-- Extending a field embedding in benchmark coordinates. -/
def Route (B : ConicProfile K) (ρ : K →+* ℂ) (σ : ℂ →+* ℂ) : Prop :=
  ∀ x, σ (B.incl x) = ρ x

structure LocalEmbeddingBounds (B : ConicProfile K) : Prop where
  route (ρ) : ∃ σ, Route B ρ σ
  lies {f : ValuationType} (hf : f.Armed) (σ : ℂ →+* ℂ) {x} (hx : x ∈ B.incl.fieldRange) :
    σ x ∈ f.K
  skirt {v : RPlace} (m : Mount v) {t} (Q : Warm v t)
    (ρ : K →+* completedAt v)
    (upper : ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
      Q.ρ L (ρ ∘ x) ≤ B.ρ L x * size v (ρ ∘ x) ^ t)
    {σ} (h : Route B (m.emb.comp ρ) σ) (d : Side) :
    Skirt B.z B.incl.fieldRange σ (m.wheel Q d)

lemma LocalEmbeddingBounds.support {D : Roof K S} (w : LocalEmbeddingBounds D.bench) {v : RPlace} {hv : v ∈ S}
    (m : Mount v) {t} {ht : 0 < t} {Q : Warm v t} {ρ : K →+* completedAt v}
    (hQ : Q ∈ ((D.sheet t ht).law v hv ρ).support)
    {σ} (h : Route D.bench (m.emb.comp ρ) σ) (d : Side) :
    Skirt D.bench.z D.bench.incl.fieldRange σ (m.wheel Q d) :=
  w.skirt m Q ρ (fun L x => (((D.sheet t ht).kind v hv ρ).perks Q hQ).upper L x) h d

structure LocalPriceBounds : Prop where
  lift : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension
  exactMount (v : RPlace) : ∃ m : Mount v, m.Exact
  ways {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (B : ConicProfile K) : LocalEmbeddingBounds B
  rational {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S} {D : Roof K S} {v} {ι : Type} {C : PriceSystem ι} (h : Ceiling D v C) :
    ∀ᶠ i in C.U, Skirt D.bench.z ⊥ (.id _) (C.wheel i)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
