module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices

/-!
## Embedding weights and products

Tray policies and sign; see Weight, ChargeScale for credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts Arith
open NumberField Filter MeasureTheory
open scoped Classical Matrix ComplexConjugate BigOperators
attribute [local instance] Arith.primes_fact

section
variable {K : Type} [Field K] [NumberField K]
variable {X : Type}
variable {B : ConicProfile K} {t : ℝ}

variable (c : FinPlace K)

/-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue for a finite place (cf. PadicSchanuel.LocalWeights.PlaceWeights). -/
abbrev nv : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K := ⟨c.abv, c.isNonarchimedean⟩

/-- Choice of archimedean orientations. -/
structure EmbeddingChoices (K : Type) [Field K] where
  emb : InfinitePlace K → K →+* ℂ
  spec (a) : InfinitePlace.mk (emb a) = a

def north (K : Type) [Field K] : EmbeddingChoices K :=
  ⟨InfinitePlace.embedding, InfinitePlace.mk_embedding⟩

/-- Archimedean law at one orientation. -/
@[ext]
structure Glow (B : ConicProfile K) (t : ℝ) (σ : K →+* ℂ) where
  law : Measure (Thermal t)
  [prob : IsProbabilityMeasure law]
  kind : Kind B none t σ law

attribute [instance] Glow.prob

/-- Local laws by place. -/
@[ext]
structure Tray (B : ConicProfile K) (t : ℝ) (d : EmbeddingChoices K) where
  arch (a) : Glow B t (d.emb a)
  finite (u : FinPlace K) : letI := nv u; SpreadDescent K B t

variable {d : EmbeddingChoices K}

def Tray.ask (T : Tray B t d) (v : Place K) [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : ℝ :=
  match v with
  | .inf a => ∫ P, Thermal.log P L (d.emb a ∘ x) ∂(T.arch a).law
  | .fin u => letI := nv u; ∫ P, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P L x ∂(T.finite u).law

def Tray.net (T : Tray B t d) (v : Place K) [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : ℝ :=
  v.weight * (T.ask v L x - B.log L x)

def Tray.PF (T : Tray B t d) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x), x ≠ 0 →
    Summable (fun v => T.net v L x) ∧ 0 ≤ ∑' v, T.net v L x

end

/-- PF terms eventually nonpositive. -/
def LateSign : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Type} {B : ConicProfile K} {t : ℝ} {d : EmbeddingChoices K}
    (T : Tray B t d) [Finite X] [Nonempty X] (L : Layout Plane X) {x : X → K}, x ≠ 0 →
      ∀ᶠ v in cofinite, T.net v L x ≤ 0

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
