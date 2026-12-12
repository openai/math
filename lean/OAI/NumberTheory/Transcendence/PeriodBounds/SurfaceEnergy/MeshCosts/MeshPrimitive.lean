module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Primitive formulations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

/-- A primitive, with full triangle recovery. -/
structure Coin {X : Type u} [MetricSpace X] [WSpace X] [Space X] (B : Form X) : Prop
    extends B.Local, Letter (old B)

/-- Promoting pre-primitives. -/
class Mint : Prop where
  make {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {b : (ℂ → X) → ℝ} (h : Letter b) :
    ∃ B, Coin B ∧ (Stays b → ∀ f, Thick f → old B f = b f)

class SurfaceValidity : Prop where
  valid {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (h : Coin B) : B.Valid

class BoundaryRecovery : Prop where
  coin {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (h : B.Valid) : Coin B

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
