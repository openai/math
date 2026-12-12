module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductInequalities
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchimedeanSamplingProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Products.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Products :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Products.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ArchMahlerLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Disks.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Replace.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Replace :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Replace.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Products.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Dichotomy.holds)
