module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedDefect

/-!
# Disjoint union and relabelling (isolated)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

class Weld : Prop where
  plus {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {ι κ : Type} [Finite ι] [Finite κ] {p : Scroll X ι} {q : Scroll X κ}
    {a b : ℝ} (ha : p.Owes a) (hb : q.Owes b) :
    (p.plus q).Owes (a + b)
  comp {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {ι κ : Type} [Finite ι] [Finite κ] {p : Scroll X ι}
    {d : ℝ} (h : p.Owes d) (k : κ ≃ ι) : (p.comp k).Owes d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
