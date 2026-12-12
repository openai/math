module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TentBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.SamplingLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Reciprocity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshTracking
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.FixedHoles
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ReflectionBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshesResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshEnergyBounds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshEnergyBounds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshEnergyBounds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Stitching.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Stitching :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Stitching.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.FixedHoles.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.FixedHoles :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.FixedHoles.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Geometry.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Geometry :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Geometry.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DigitBand.holds.{0})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Ground.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Ground :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Ground.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DigitBand.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Twist.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Tracking.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Tracking.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Tracking.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Geometry.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Tracking.holds.{«u»})
