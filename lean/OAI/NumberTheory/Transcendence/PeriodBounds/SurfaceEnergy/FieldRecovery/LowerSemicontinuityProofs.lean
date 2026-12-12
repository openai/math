module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedCompletion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ReferenceScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Flow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RadiusVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryRates
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.CompletionPurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.VaryingTargets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ScaleComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FlowEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RateContinuity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Rescaling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Pullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RateLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistence.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Cloud.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Cloud.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Cloud.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{«u», «v»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{«v», «v»})
