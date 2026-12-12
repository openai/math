module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.SplitMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.TemperatureTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DefectCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ExactFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.AuxiliaryLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ThermalEntropy
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldBand
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldCapsLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldCapsLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldCapsLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
