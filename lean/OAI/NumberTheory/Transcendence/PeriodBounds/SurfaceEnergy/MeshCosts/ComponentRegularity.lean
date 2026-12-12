module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UnionInvariance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SamplingDistances
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.FaceMatching

/-!
# Satin input and component holomorphy, via MetricMesh
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

theorem Satin.of_prerequisites.{u} [ReferenceCharts] [WeakCalculus.EdgeCharts] [WeakCalculus.Twist] : Satin.{u} where
  hold hp := by intros; exact hp.hold_of_faceLip (by assumption)

theorem ComponentHol.of_prerequisites [WeakCalculus.EdgeCharts] : ComponentHol := by
  unfold ComponentHol
  intros ι κ S T _ _ _ _ _ _ _ _ f M N p q g G c hp hq h
  exact h.hol hp hq c (fun _ _ _ => rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
