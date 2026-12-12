module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Disk covering of a multiply punctured domain: statement

Auxiliary connectedness and surjectivity. Also harmonic measure backing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
open Set Filter Metric

class Archipelago : Prop where
  connected {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {P : Set ℂ}
      (hp : P.Finite) {r : ℝ} (hr : 0 < r)
      (sub : ∀ p ∈ P, closedBall p r ⊆ Ω)
      (sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*r < dist p q) :
    IsPreconnected {z ∈ Ω | ∀ p ∈ P, r < dist z p}
  surj {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {f z} (hf : ChartDisk Ω z f) :
    SurjOn f (ball 0 1) Ω
  simply : IsSimplyConnected (ball (0:ℂ) 1)

open OAI.Analysis.Harmonic MeasureTheory

structure PlanarBoundaryLaws : Prop where
  perron : Perron
  sail : Sail
  archipelago : Archipelago
  represent {s : Set ℂ} (hs : ExteriorBallDomain s)
      {z μ} (law : HasLaw s z μ)
      {f : ℂ → ℝ} (hf : ContinuousOn f (frontier s)) :
    Integrable f μ ∧
    ∀ u, ContinuousOn u (closure s) → OAI.Analysis.Harmonic.Subharmonic u s → OAI.Analysis.Harmonic.Subharmonic (-u) s →
      EqOn u f (frontier s) → (∫ w, f w ∂μ) = u z

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
