module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ExpressionTests
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ArithmeticPivot
import OAI.NumberTheory.Transcendence.VolumeComparison.FormulaTestsProofs

public section

theorem OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTests.holds :
    OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTests :=
  @OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTests.of_prerequisites
    (@OAI.NumberTheory.Transcendence.VolumeComparison.FormulaTests.holds)
