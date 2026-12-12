module

public import OAI.NumberTheory.Transcendence.Exponential.Headline
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! # Euler Pi -/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs :=
  @OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpAndPi :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EAndPi.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EAndPi :=
  @OAI.NumberTheory.Transcendence.Exponential.EAndPi.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.SumAndProduct.assembled :
    OAI.NumberTheory.Transcendence.Exponential.SumAndProduct :=
  @OAI.NumberTheory.Transcendence.Exponential.SumAndProduct.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EAndPi.assembled)
