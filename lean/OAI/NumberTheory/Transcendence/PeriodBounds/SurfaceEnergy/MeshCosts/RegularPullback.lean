module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtension

/-!
# Two inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff

class Slide.{u} : Prop where
  jac {X : Type u} [PseudoMetricSpace X] {f : ℂ → X} (p : Chapel f) {z} (hz : z ∈ p.s) :
    mapJac f z = mapJac p.g (z + p.a)

class Hop : Prop where
  ae {s t : Set ℂ} (hs : IsOpen s) (ht : MeasurableSet t)
    {e : ℂ → ℂ} (m : MapsTo e s t)
    (he : ContDiffOn ℝ ∞ e s) (hde : ∀ z ∈ s, (fderiv ℝ e z).det ≠ 0)
    {P : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict t, P z) :
    ∀ᵐ z ∂volume.restrict s, P (e z)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
