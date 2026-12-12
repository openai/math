module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Tile

/-!
# Distance fields over the upper half-plane

Each upper half-plane parameter gives a strongly convex virtual distance
on a metric space with chords and circle centers. The distances obey a
submean inequality along analytic disks in the parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis.Harmonic Schanuel Schanuel.CAT MeasureTheory Metric
open scoped UpperHalfPlane

/-- A family of distance functions satisfying convexity and a disk submean inequality. -/
structure UpperHalfPlaneDistanceField (X : Type*) [MetricSpace X] [Space X] [WSpace X] where
  D : ℍ → X → ℝ
  nonneg (τ) (a) : 0 ≤ D τ a
  upper (τ) (a b) : D τ a ≤ D τ b + dist b a
  lower (τ) (a b) : dist a b ≤ D τ a + D τ b
  strong (τ) (a b) (t : unitInterval) :
    D τ (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * D τ a ^ 2 + t * D τ b ^ 2 - t * (1 - t : ℝ) * dist a b ^ 2
  disk (t : ℂ → ℍ) (hol : AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (closedBall 0 1))
      (u : C(Circle, X)) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
      D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
