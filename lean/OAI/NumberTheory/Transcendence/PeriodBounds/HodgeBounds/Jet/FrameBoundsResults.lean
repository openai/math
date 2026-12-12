module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Harbors.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Harbors :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Harbors.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})
