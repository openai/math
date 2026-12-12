module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PriceExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelectionProofs

public section

theorem OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection.holds :
    OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection :=
  @OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Optics.holds)
