module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.MahlerBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchimedeanSamplingProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerHeightLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerHeightLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerHeightLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchMahlerLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Disks.holds)
