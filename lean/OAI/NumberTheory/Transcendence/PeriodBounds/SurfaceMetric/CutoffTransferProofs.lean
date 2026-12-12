module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffConvergence
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatLocalDensitiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDominationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoffProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Ink.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Radial.holds.{«u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Beach.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Beach.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Beach.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDominationLaws.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»})
