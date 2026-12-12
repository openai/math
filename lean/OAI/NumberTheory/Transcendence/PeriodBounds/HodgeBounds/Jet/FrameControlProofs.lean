module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Keeps.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Keeps :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Keeps.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
