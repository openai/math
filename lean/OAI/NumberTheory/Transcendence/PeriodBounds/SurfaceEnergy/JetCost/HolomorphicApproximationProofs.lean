module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterLayers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Stabilization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.BoundedPresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.JetInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplifiedTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.MeromorphicTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.HolomorphicApproximation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletedTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletedTransportProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphTheoremsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DiskInterpolationProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Ferry.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Ferry.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Ferry.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Streams.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletionRestriction.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{«u», (0+1)})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Breeze.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Breeze :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Breeze.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TranslatedPoints.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ScoreVariables.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Water.holds.{(0+1)})
