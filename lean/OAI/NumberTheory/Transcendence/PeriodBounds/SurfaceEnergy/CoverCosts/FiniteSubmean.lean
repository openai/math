module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# WeakStepBounds in the finite case

The start for MeshCosts inheritance (*Arithmetic estimates* §C.9).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts

universe u

class GateAmplification : Prop where
  glows
      {S U : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace U]
      {q : U → S} (hq : Reg q)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {B : Form X} {ρ : deck q →* (X ≃ᵢ X)}
      (hfin : Finite ρ.range) (hb : B.Valid) (hi : Braid B ρ) :
    MaxwellEstimates B ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
