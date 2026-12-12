module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.MeromorphicTransport

/-!
# Across the delta

Statement bridge from bounded raw venues to (possibly unbounded)
hosted targets. Also an existence result (for bootstrapping the real
case of fee laws).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT

/-- Existence of a pure target containing a metric line. -/
def IsometricLine : Prop :=
  ∃ (X : Type 1) (_ : MetricSpace X) (_ : WSpace X) (_ : Space X),
    CompleteSpace X ∧ DiskSpace X ∧ PureSpace X ∧ ∃ f : ℝ → X, Isometry f

/-- Venue fees satisfy rate laws. -/
class Bloom : Prop where
  pure
    {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {X : ThermalReg W.thermalScale}
    {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y] [DiskSpace Y]
    [Nonempty Y]
    {loc : Y → Cell W X} {R : ℝ} (hr : 0 < R) (h : Venue loc R) :
    PureSpace Y

/-- Host fees satisfy rate laws. -/
class PureTargets.{u} : Prop where
  stock : Stock
  pure
    {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {X : ThermalReg W.thermalScale}
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
    {loc : Y → LocusState W X} (h : Hosted loc) :
    PureSpace Y

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
