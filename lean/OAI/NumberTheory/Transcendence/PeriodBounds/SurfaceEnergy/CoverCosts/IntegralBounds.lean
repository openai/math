module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# A few bounds needed for integrating costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open scoped unitInterval

universe u

class Buoy : Prop where
  hold
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      (hp : M.Realizes g p)
      {X : Type u} [MetricSpace X] {f : S → X} {L : ℝ≥0}
      (hl : FaceLip L (fun i => f ∘ p i)) :
    Hold f
  chordHold
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {X : Type u} [MetricSpace X] [Space X]
      {f g : S → X} (hf : Hold f) (hg : Hold g) (t : I) :
    Hold (fun x => chord (f x) (g x) t)
  bound
      {ι : Type} [Finite ι] {g : Cloth ι} (hg : Cloth.Smooth g) (L : ℝ≥0) :
    ∃ C : ℝ, ∀ {X : Type u} [MetricSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] {f : ι → ℂ → X},
      FaceLip L f → ∑' i, energy (g i) (f i) patch ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
