module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weak heat inequality in conformal coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open MeasureTheory Set Filter Metric
open scoped Topology

open scoped Laplacian

/-- Negative of the heat operator's formal adjoint, multiplied by the area density (`w`). -/
def rhs (w : ℂ → ℝ) (φ : ℝ → ℂ → ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  Δ (φ t) z + deriv (fun r => φ r z) t * w z

/-- Distributional subsolution: compact spatial support, nonnegative
test on any nonnegative time interval, including the two boundary terms.
In particular this tests the distribution on compactly supported smooth
tests on each open time interval of positive times. Distributions from
continuous L¹-local paths are paired by first integrating in space;
no need to choose jointly measurable representatives. -/
structure Subcaloric (s : Set ℂ) (w : ℂ → ℝ) (d : ℝ → ℂ → ℝ) : Prop where
  slice ⦃K : Set ℂ⦄ (hK : K ⊆ s) (hc : IsCompact K) ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    IntegrableOn (d t) K
  trace ⦃K : Set ℂ⦄ (hK : K ⊆ s) (hc : IsCompact K) ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    Tendsto (fun r => ∫ z in K, |d r z - d t z|) (𝓝[Ici 0] t) (𝓝 0)
  test ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hab : a ≤ b)
      ⦃φ : ℝ → ℂ → ℝ⦄ (hs : ContDiff ℝ 2 (Function.uncurry φ))
      ⦃K : Set ℂ⦄ (hK : K ⊆ s) (hc : IsCompact K)
      (hp : ∀ t z, z ∉ K → φ t z = 0) (hn : ∀ t z, 0 ≤ φ t z) :
    (∀ t ∈ Icc a b, IntegrableOn (fun z => d t z * (φ t z * w z)) s ∧
      IntegrableOn (fun z => d t z * rhs w φ t z) s) ∧
    IntervalIntegrable (fun t => ∫ z in s, d t z * rhs w φ t z) volume a b ∧
    (∫ z in s, d b z * (φ b z * w z)) - (∫ z in s, d a z * (φ a z * w z)) ≤
      ∫ t in a..b, ∫ z in s, d t z * rhs w φ t z

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
