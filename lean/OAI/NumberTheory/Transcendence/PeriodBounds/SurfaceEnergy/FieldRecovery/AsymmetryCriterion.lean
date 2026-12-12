module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.OrientationDependence

/-!
# Criteria for asymmetry (assembly intermediate)
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open scoped ComplexConjugate

universe u

class AsymmetryCriterion : Prop where
  /-- Opposite handed weakHarmonic disks with same boundary, distinct centers. -/
  opponent
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {f g : ℂ → X} (hf : LocallyLipschitz f) (wf : WHolo f univ)
      (hg : LocallyLipschitz g) (wg : WHolo (g ∘ conj) univ)
      (e : EqOn f g (sphere 0 1)) (d : f 0 ≠ g 0) :
    (∀ c : X, OrientationSensitive c) ∧ ∃ B : Form X, B.Valid ∧ 0 < diff B (closedBall 0 1) f g
  /-- Oscillation bound, barring asymmetry. -/
  gleam
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {s : Set X} (hs : IsClosed s) (w : WClosed s) (conv : Geoconvex s)
      {M : ℝ} (m : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ M)
      {c} (hc : c ∈ s) (n : ¬ OrientationSensitive c s)
      {R : ℝ} (hr : 0 < R)
      {f : ℂ → X} (hf : WHolo f (closedBall 0 R)) (sf : MapsTo f (closedBall 0 R) s)
      {a : ℝ} (ha : 0 ≤ a) (sm : a ≤ R / 2) :
    dist (f 0) (f a) ^ 2 ≤ 4 * M ^ 2 * (a / R)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
