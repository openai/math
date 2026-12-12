module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDistance

/-!
# Backing the surface settings: uniformization

In particular toward the complete metrics and model disks of *Arithmetic estimates*
§C.10 and §G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Metric Set Topology Filter MeasureTheory TopologicalSpace
open scoped UpperHalfPlane

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

/-- A disk uniformization with normalized density.
In particular, every holomorphic map locally lifts. -/
structure Poincare (g : ConformalMetric S) (π : ℂ → S) : Prop where
  hol (z : ℂ) : z ∈ ball 0 1 → HolAt π z
  surj : Function.Surjective ((ball 0 1).domRestrict π)
  cover : IsCoveringMap ((ball 0 1).domRestrict π)
  speed (z : ℂ) : z ∈ ball 0 1 → g.speed π z = 2 / (1 - ‖z‖^2)
  lift {f : ℂ → S} {z w : ℂ} (hf : HolAt f z) (hw : w ∈ ball 0 1) (h : π w = f z) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z ∧ φ z = w ∧ π ∘ φ =ᶠ[𝓝 z] f

end

/-- Existence on a plane open of a hyperbolic uniformization with
indicated density. -/
def HasPoincare (u : Set ℂ) (f : ℂ → ℝ) : Prop :=
  ∃ U : Opens ℂ, (U : Set ℂ) = u ∧ ∃ (p : ℍ → U) (g : ConformalMetric U),
    Model .hyp p ∧ Fits .hyp p g ∧
      ∃ c : Tile U, c.source = u ∧ ∀ z ∈ u, (c z : ℂ) = z ∧ g.stretch c z = f z

class SurfaceUniformization : Prop where
  gown
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {k : Kind} {p : k.Plane → S} (hp : Model k p) :
    ∃ g, Fits k p g
  metric
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [ConnectedSpace S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} (hp : Model k p) (hg : Fits k p g) :
    (letI := g.metricSpace; CompleteSpace S) ∧
    ∃ h : ConformalMetric k.Plane, h.Pull g p ∧ ∀ x y, h.d x y = dist x y
  independent
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p q : ℍ → S} {g : ConformalMetric S}
    (hp : Model .hyp p) (hg : Fits .hyp p g) (hq : Model .hyp q) :
    Fits .hyp q g
  unique
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {k : Kind} {p : k.Plane → S} {g h : ConformalMetric S}
    (hp : Model k p) (hg : Fits k p g) (hh : Fits k p h) :
    ∀ (c : Tile S), EqOn (g.stretch c) (h.stretch c) c.source
  finite
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} (hp : Fleet k p) (hg : Fits k p g) :
    IsFiniteMeasure g.area
  line (U : Opens ℂ) (h : (U : Set ℂ)ᶜ.Finite) :
    ((U : Set ℂ)ᶜ.Nontrivial → ∃ p : ℍ → U, Fleet .hyp p) ∧
    (∀ p : ℍ → U, Model .hyp p → (U : Set ℂ)ᶜ.Nontrivial)
  disk_coordinates
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : ℍ → S} {g : ConformalMetric S} (hp : Model .hyp p) (hg : Fits .hyp p g) (z : ℍ) :
    ∃ c : Tile ℍ, c.source = ball 0 1 ∧ c.target = univ ∧ c 0 = z ∧ Poincare g (p ∘ c)
  disk : HasPoincare (ball 0 1) fun z => 2 / (1 - ‖z‖^2)
  punctured : HasPoincare (ball 0 1 \ {0}) fun z => 1 / (‖z‖ * (-Real.log ‖z‖))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
