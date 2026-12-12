module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.GaugeTests
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation

/-!
# Moving isometries

*Arithmetic estimates* §C.9 (hedge), including in the actual amplified target.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

def MovingIsometries : Prop :=
  ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      [Lattice X] [ShiftedLattice.Book X] [ShiftedLattice.Priced X],
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (f g : S → X) (G : S → X → X),
      Lip f ∧ Lip g ∧ Hold f ∧ Hold g ∧ cost f < cost g ∧ cost g ≠ ⊤ ∧
      (∃ x y, G x ≠ G y) ∧
      (∀ z, Isometry (G z) ∧ Function.Surjective (G z) ∧ WMap (G z) ∧ G z (f z) = g z) ∧
      (∀ a, Lip (fun z => G z a))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
