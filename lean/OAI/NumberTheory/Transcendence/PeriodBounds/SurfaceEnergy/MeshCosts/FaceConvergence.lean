module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# One-face convergence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
    {U : Ultrafilter κ} {o : ∀ i, X i}

/-- One-face Lipschitz approximation. -/
structure Tow (A : ∀ i, ℂ → X i) (f : ℂ → UL U o) : Prop where
  lip : ∃ L : ℝ≥0, ∀ᶠ i in U, LipschitzOnWith L (A i) patch
  point (z) (hz : z ∈ patch) : UL.Lim (fun i => A i z) (f z)

/-- One-face strong approximation. -/
structure PanelConvergence (A : ∀ i, ℂ → X i) (f : ℂ → UL U o) : Prop extends Tow A f where
  energy {g} (hg : Good g) :
    Tendsto (fun i => energy g (A i) patch) U (𝓝 (energy g f patch))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
