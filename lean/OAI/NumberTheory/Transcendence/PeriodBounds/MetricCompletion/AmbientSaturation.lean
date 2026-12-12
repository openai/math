module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.IsometricEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Ambient saturation predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceMetric SurfaceEnergy

variable {R : Type 1} [GateSystem R] (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)]

structure Anchorage where
  Y : R → Type 1
  [wires : Wires Y]
  [metric : ∀ A, MetricSpace (Y A)]
  [nonempty : ∀ A, Nonempty (Y A)]
  [space : ∀ A, Space (Y A)]
  [complete : ∀ A, CompleteSpace (Y A)]
  [rig : IsometricGates Y]
  [nice : Nice Y]
  [sat : Saturated Y]
  pipe : WireEmbedding X Y

namespace Anchorage

attribute [instance] wires metric nonempty space complete rig nice sat

variable [∀ A, WSpace (X A)]

structure Spray extends Anchorage X where
  [w : ∀ A, WSpace (Y A)]
  [disk : ∀ A, DiskSpace (Y A)]
  [pure : ∀ A, PureSpace (Y A)]
  [wet : PreservesInterpolation Y]
  drip : pipe.PreservesMeans

-- Activate Spray instances locally if needed (Y might not determine the spray).

end Anchorage

end OAI.NumberTheory.Transcendence.PeriodBounds
