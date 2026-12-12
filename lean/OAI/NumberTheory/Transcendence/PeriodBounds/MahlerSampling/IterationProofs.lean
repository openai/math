module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Iteration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Roots
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.HeightConvergence
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchimedeanSamplingProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.RadicalLimit.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.RadicalLimit :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.RadicalLimit.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchMahlerLaws.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SingleSamplingExists.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SingleSamplingExists :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SingleSamplingExists.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.RadicalLimit.holds)
