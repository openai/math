module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Hilbert
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Iteration
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerMeasureProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.IterationProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.LocalSamplingExists.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.LocalSamplingExists :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.LocalSamplingExists.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerHeightLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SingleSamplingExists.holds)
