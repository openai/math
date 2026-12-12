module

public import OAI.Analysis.Harmonic.Disc

/-!
# Radial boundary values

Vocabulary for solving on a disk with measurable boundary data, or
speaking of radial exits.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

variable {X : Type*} [MetricSpace X]

def Radial (u : ℂ → X) (ζ : Circle) (x : X) : Prop :=
  Tendsto (fun r : ℝ => u (r * (ζ:ℂ))) (𝓝[<] 1) (𝓝 x)

structure Trace (u : ℂ → X) (b : Circle → X) : Prop where
  bounded : Bornology.IsBounded (u '' ball 0 1)
  radial : ∀ᵐ ζ ∂OAI.Analysis.Harmonic.circleMeasure, Radial u ζ (b ζ)

def LebPoint (b : Circle → X) (ζ : Circle) : Prop :=
  Tendsto (fun r => ⨍ ξ in closedBall ζ r, dist (b ξ) (b ζ) ∂OAI.Analysis.Harmonic.circleMeasure)
    (𝓝[>] 0) (𝓝 0)

def kernel (z : ℂ) (ζ : Circle) : ℝ :=
  (1 - ‖z‖^2) / ‖(ζ:ℂ) - z‖^2

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
