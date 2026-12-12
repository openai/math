module

public import OAI.NumberTheory.Transcendence.Exponential.Headline
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Again
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! # Exponential Powers -/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.TauAndLogs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.TauAndLogs :=
  @OAI.NumberTheory.Transcendence.Exponential.TauAndLogs.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.ExpExpProduct.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpExpProduct :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpExpProduct.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.TauAndLogs.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ExpExp.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpExp :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpExp.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpExpProduct.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_two_pi_i_log_two_log_three :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![2 * Real.pi * Complex.I, ↑(Real.log 2), ↑(Real.log 3)] :=
  OAI.NumberTheory.Transcendence.Exponential.TauAndLogs.assembled
