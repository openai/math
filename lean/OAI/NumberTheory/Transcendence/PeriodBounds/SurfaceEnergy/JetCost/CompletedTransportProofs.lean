module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletedTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.JetInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.GraphEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBoundsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletionRestriction.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletionRestriction :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletionRestriction.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Sail.holds.{(0+1)})
