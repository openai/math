module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts

/-!
# Hölder estimate input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

class Satin : Prop where
  hold
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    {X : Type u} [MetricSpace X]
    (f : S → X) {L} (hf : FaceLip L (fun j => f ∘ p j)) :
    Hold f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
