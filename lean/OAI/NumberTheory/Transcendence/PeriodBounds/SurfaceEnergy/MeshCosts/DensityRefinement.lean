module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities

/-!
# Triangle refinement of β
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe v

class Comb : Prop where
  stays {X : Type v} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} (h : B.Local) : Stays (old B)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
