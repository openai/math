module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomains
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.HarmonicMeasure
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.HoleRemoval
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExcursionExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.excursionExistence_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.perron_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlanarBoundaryLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlanarBoundaryLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.holeBounds_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Archipelago.holds)
