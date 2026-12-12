module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Obtain conformal mesh
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

theorem ConformalMeshes.of_prerequisites [WeakCalculus.EdgeCharts] : ConformalMeshes where
  realize {ι} _ {M} hc _ hg := by
    obtain ⟨S,_,_,p,hp⟩ := M.exists_presents
    obtain ⟨_,_,h⟩ := WeakCalculus.EdgeCharts.realize hp hc hg
    exact ⟨S,inferInstance,inferInstance,by assumption,p,h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
