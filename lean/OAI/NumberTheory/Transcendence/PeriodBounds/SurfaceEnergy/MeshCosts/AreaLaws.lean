module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity

/-!
# Area input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Filter Set MeasureTheory MetricMesh
open scoped NNReal

open scoped Topology

class Dry.{u} : Prop where
  zero {X : Type u} [PseudoMetricSpace X] (f : ℂ → X) (z v : ℂ) (hv : v ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, f (z + t • v) = f z) :
    mapJac f z = 0

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
