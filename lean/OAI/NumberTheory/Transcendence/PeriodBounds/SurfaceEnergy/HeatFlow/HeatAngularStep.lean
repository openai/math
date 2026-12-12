module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskWalk

/-!
# One-step angular walk law
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric Set Filter Metric
open scoped Topology OAI.Analysis.Harmonic
open MeasureTheory Set Metric
open OAI.NumberTheory.Transcendence.Schanuel CAT

@[expose]
def Angular {k : Kind} (r : ℝ) (K : k.Plane → Measure k.Plane) : Prop :=
  ∀ x c, Rim x r c → MeasurePreserving (fun z : Circle => c z) OAI.Analysis.Harmonic.circleMeasure (K x)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
