module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.RationalSupport

/-!
## Arithmetic price data, all places of a totally imaginary number field

* Algebraic category over K for finite prices (continuous extension).
* Both orientations at infinity, conjugate laws.
* Uniform embedding averages, so local norms automatically get the right weights.
* Logarithms are natural (dummy value zero, use for nonzero tensors).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory Arith TopologicalSpace
attribute [local instance] Arith.primes_fact
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

@[implicit_reducible] def coldNorm (p : Nat.Primes) (σ : K →+* ℂ_[p.val]) : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K where
  ν := NumberField.place σ
  ultrametric x y := by
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..

def FinitePlace (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) : Prop :=
  ∃ p σ, coldNorm p σ = c

section Finite
variable (K) [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K]

/-- Finite law at an absolute value on K. -/
structure SpreadDescent (B : ConicProfile K) (t : ℝ) where
  law : Measure (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t)
  [prob : IsProbabilityMeasure law]
  invariant (z : Plane) : law.map (fun P => P.translate z) = law
  upper (P) (h : P ∈ law.support)
    {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ B.ρ L x * vectorSupNorm x ^ t

attribute [instance] SpreadDescent.prob

end Finite

/-- Local laws for one charge. -/
structure Portion (B : ConicProfile K) (t : ℝ) where
  law : (K →+* ℂ) → Measure (Thermal t)
  [prob (σ) : IsProbabilityMeasure (law σ)]
  kind (σ) : Kind B none t σ (law σ)
  mirror (σ) : (law σ).map Thermal.conjugate = law (mirror σ)
  finite (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) : FinitePlace c → @SpreadDescent K _ c B t

attribute [instance] Portion.prob

namespace Portion
variable {B : ConicProfile K} {t : ℝ} (D : Portion B t)

def finiteAt (p : Nat.Primes) (σ : K →+* ℂ_[p.val]) :
    letI := coldNorm p σ
    SpreadDescent K B t :=
  D.finite _ ⟨_,_,rfl⟩

/-- Expected logarithm, embedding-averaged at each rational place. -/
def mean {X : Type} [Finite X] [Nonempty X]
    (v : RPlace) (L : Layout Plane X) (x : X → K) : ℝ :=
  match v with
  | none => 𝔼 σ, ∫ P, Thermal.log P L (σ ∘ x) ∂(D.law σ)
  | some p => 𝔼 σ, letI := coldNorm p σ; ∫ P, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P L x ∂(D.finiteAt p σ).law

def PF : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K), x ≠ 0 →
    Summable (fun v => D.mean v L x - B.log L x) ∧
      0 ≤ ∑' v, (D.mean v L x - B.log L x)

end Portion

variable (K) in
/-- Arithmetic price data for all charges. -/
structure Prices where
  bench : ConicProfile K
  portion (t : ℝ) : 0 < t → Portion bench t
  pf (t : ℝ) (ht : 0 < t) : (portion t ht).PF

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
