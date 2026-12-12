module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ThetaComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FieldTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Approximation
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ThetaHeat
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FieldTransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureLimitProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DirichletInequalitiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Fuel.MaskLawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimitsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspCostProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadingsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotApproximationProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.CuspTransport.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.CuspTransport :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.CuspTransport.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.Coupon.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Grids.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput.Bottoms.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.DigitLimitLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Postmark.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CoverTransportLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Stock.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Arch.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Cloud.holds.{0, (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterMap.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureLimits.holds.{0})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
