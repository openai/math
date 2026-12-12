module

public import OAI.NumberTheory.Transcendence.Arith.CFT.HasseSpec
import OAI.NumberTheory.Transcendence.Arith.CFT.Hasse
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates

/-! # Motivic And Curve Periods -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.CFT.HasseNorm.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.HasseNorm :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.HasseNorm.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assembled)
