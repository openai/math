module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.ScalarEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Weight.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Weight :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Weight.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceCharts.holds)
