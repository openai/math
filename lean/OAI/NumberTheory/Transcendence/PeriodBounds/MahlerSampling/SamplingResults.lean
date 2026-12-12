module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Hilbert
import OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDistribution
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.HilbertProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.EtaleSamplingExists.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.EtaleSamplingExists :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.EtaleSamplingExists.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Arith.Prime.PIT.CyclicChebotarev.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.LocalSamplingExists.holds)
