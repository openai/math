module

public import OAI.Analysis.Harmonic.Subharmonic

/-!
# Harmonic measure

Characterization of harmonic measure for bounded planar open sets
and Dirichlet problem with exterior-ball condition (definitions and
statements).
-/

@[expose] public section

noncomputable section

open Metric Filter Set

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

/-- Bounded plane domain with an exterior tangent ball at every point of its frontier. -/
structure ExteriorBallDomain (s : Set ℂ) : Prop where
  isOpen : IsOpen s
  bounded : Bornology.IsBounded s
  tangent : ∀ z ∈ frontier s, ∃ a : ℂ, z ≠ a ∧ Disjoint (ball a (dist z a)) s

/-- Characterization of harmonic measure by harmonic functions.
Harmonic = both function and negative subharmonic (`OAI.Analysis.Harmonic.Subharmonic`). -/
structure HasLaw (s : Set ℂ) (z : ℂ) (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ w ∂μ, w ∈ frontier s
  mean : ∀ {f : ℂ → ℝ}, ContinuousOn f (closure s) → OAI.Analysis.Harmonic.Subharmonic f s → OAI.Analysis.Harmonic.Subharmonic (-f) s →
    (∫ w, f w ∂μ) = f z

class Perron : Prop where
  extend {s} (hs : ExteriorBallDomain s) {f : ℂ → ℝ} (hf : ContinuousOn f (frontier s)) :
    ∃ u, ContinuousOn u (closure s) ∧ OAI.Analysis.Harmonic.Subharmonic u s ∧ OAI.Analysis.Harmonic.Subharmonic (-u) s ∧ EqOn u f (frontier s)
  exists_law {s} (hs : ExteriorBallDomain s) {z} (hz : z ∈ s) : ∃ μ, HasLaw s z μ
  unique {s} (hs : ExteriorBallDomain s) {z μ ν} (hμ : HasLaw s z μ) (hν : HasLaw s z ν) : μ = ν
  submean {s} (hs : ExteriorBallDomain s) {z} (hz : z ∈ s) {μ} (hμ : HasLaw s z μ)
      {f} (hf : ContinuousOn f (closure s)) (hp : OAI.Analysis.Harmonic.Subharmonic f s) :
    f z ≤ ∫ w, f w ∂μ

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
