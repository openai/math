module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.FieldCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FieldTails
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspCorrection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MovingFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Deposit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DilationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.ClosedModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FieldTailsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MovingFieldsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitPullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CommutingSymmetries
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.DepositProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Circuit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.MenuProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostCertificateProof
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.ClosedModelsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DirichletInequalitiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.IntegralBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CommonCoverProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AssignedPrimitivesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransferProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Weld.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Weld.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Weld.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Score.holds.{«u», «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PairedData.holds.{«u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitPullback.holds.{«u», «v», «w»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitPullback.{«u», «v», «w»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitPullback.of_prerequisites.{«u», «v», «w»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«w»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{«u», (max «v» «w»)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Flame.holds.{«v», «w»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{«v», «w»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DilationBounds.holds.{«u», (max «v» «w»)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates.holds.{«u», «w»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Polish.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Polish.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Polish.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryRecovery.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Comb.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Mint.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceValidity.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DilationBounds.holds.{«u», «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Sealed.holds.{«u», «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Scale.holds.{«u», «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates.holds.{«u», «u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Turret.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Buoy.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Sealed.holds.{«u», «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Buoy.holds.{«v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{«v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Sealed.holds.{«v», «v»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Nets.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PairedData.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ScalarPrimitive.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.holds.{«u», «v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ScalePricing.holds.{«u», «v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts.holds.{«v»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.holds.{(0+1), (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnergyLaws.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.GateAmplification.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.CostSemicontinuity.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.PairPricing.holds.{(0+1), (0+1), (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Stamp.Press.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Stamp.Press :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Stamp.Press.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.PairPricing.holds.{(0+1), (0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ScalePricing.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cargo.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Ticket.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.holds.{(0+1), (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CircuitInequalities.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CircuitInequalities :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CircuitInequalities.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.ClosedRealization.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.Plate.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceCostRules.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.PairPricing.holds.{(0+1), (0+1), (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Deposit.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Deposit :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Deposit.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Jacket.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Billing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CoverTransportLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CoverTransportLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CoverTransportLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ExistenceOfSamples.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Spray.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Tablet.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Course.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Arch.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Beach.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{(0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FiniteShiftCosts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FiniteShiftCosts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FiniteShiftCosts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CircuitInequalities.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.H6Bound.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.H6Bound :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.H6Bound.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Deposit.holds)
