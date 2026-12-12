module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Two inputs, isolated

Existence of conformal structures (MetricMesh etc.).
Area approached by energies (MetricVelocity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

class ConformalMeshes : Prop where
  realize {ι : Type} [Finite ι] {M : Mesh ι} (hc : M.Closed)
    {g : Cloth ι} (hg : Cloth.Smooth g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (p : ι → ℂ → S), M.Realizes g p

class AreaApproximation : Prop where
  melt {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Good g ∧ energy g f patch ≤ mapArea f patch + ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
