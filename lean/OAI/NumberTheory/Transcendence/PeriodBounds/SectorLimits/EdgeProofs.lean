module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.Edge
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.Spread
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ValueGroupExtension
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ModelConvergenceProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.FiniteEdge.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.FiniteEdge :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.FiniteEdge.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorLimitLaws.holds)
