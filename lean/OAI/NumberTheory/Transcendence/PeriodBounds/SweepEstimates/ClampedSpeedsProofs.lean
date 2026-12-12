module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FormBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Interference
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.ShearDirections
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DensityPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HomogeneousFields
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.CanonicalGauge
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PairMeasurements
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.NullDirections
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Barycenters
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SphericalField
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FlatFields
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DensityPrimitiveProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.PricingProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlowProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFlowPropertiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldCompletenessProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatWalkLimitProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFlowPropertiesResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.OrbitGermProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.CayleyMonodromyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CircuitInequalities.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.CostSemicontinuity.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{0, (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitPullback.holds.{(0+1), 0, (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Polish.holds.{(0+1), 0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DilationBounds.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FiniteShiftCosts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.PrimitiveCosts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.PrimitiveCosts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.PrimitiveCosts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Engine.holds.{0, (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.PrimitiveCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.DiskWalkLaws.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Bus.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Stove.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Fields.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DilationBounds.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergyBounds.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cross.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Rotation.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MonodromyFlowLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MonodromyFlowLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Press.homogeneousFields_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Stove.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.DiskWalkLaws.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Flat.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Flat :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Flat.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cross.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Stove.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.CostSemicontinuity.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Boiler.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Boiler :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Boiler.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MonodromyFlowLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Stove.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Functorial.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HeatPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Average.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Average.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Average.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Lead.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Lead :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Lead.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Lead.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.UnitaryActionLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Kinetic.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Kinetic :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.kinetic_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds.holds)
