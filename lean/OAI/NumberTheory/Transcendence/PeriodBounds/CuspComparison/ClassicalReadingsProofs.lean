module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CostCertificate
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Postmark.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Postmark :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Postmark.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformArithmeticCorrection.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Edge.holds.{(0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableDiskLaws.holds)
