module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Transverse
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergies
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowSplitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.GridFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PolarizedVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FirstVariationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.VariationEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatWalkLimitProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFlowPropertiesResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SchwarzProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.CayleyMonodromyProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.FirstVariation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.FirstVariation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.FirstVariation.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Stoker.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Stoker :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.rowSplitting_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Kinetic.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MonodromyFlowLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Stove.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Functorial.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.DiskWalkLaws.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Season.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Season :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.columnEnergies_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Stoker.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Relaxation.holds.{(0+1)})
