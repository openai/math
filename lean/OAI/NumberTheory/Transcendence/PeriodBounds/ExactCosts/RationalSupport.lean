module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.LocalPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Base
public import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorNorm

/-!
## Support laws at rational places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory Arith TopologicalSpace
attribute [local instance] Arith.primes_fact
open VolumeComparison
open scoped Matrix

def size {X : Type} [Fintype X] (v : RPlace) (x : X → completedAt v) : ℝ :=
  match v with
  | none => eu x
  | some _ => PadicSchanuel.LocalWeights.vectorSupNorm x

variable {K : Type} [Field K]

/-- Pointwise upper bounds and kernel charge. -/
structure PriceBounds (B : ConicProfile K) (v : RPlace) {t : ℝ}
    (σ : K →+* completedAt v) (P : Warm v t) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L (σ ∘ x) ≤ B.ρ L x * size v (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    (M : Matrix X Y K) (y : Y → completedAt v) :
    P.ρ LX (M.map σ *ᵥ y) ≤
      B.ρ (LX.prod LY) (vec M) * opNorm v (M.map σ) ^ t * P.ρ LY y

def mirror (σ : K →+* ℂ) := (starRingEnd ℂ).comp σ

structure Kind (B : ConicProfile K) (v : RPlace) (t : ℝ)
    (σ : K →+* completedAt v) (μ : Measure (Warm v t)) : Prop where
  invariant (z : Plane) : μ.map (fun P => P.translate z) = μ
  perks (P) : P ∈ μ.support → PriceBounds B v σ P

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
