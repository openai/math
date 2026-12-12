module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBound
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.UpperEstimate
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ValueGroupExtension

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPriceBounds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPriceBounds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPriceBounds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension.holds)
