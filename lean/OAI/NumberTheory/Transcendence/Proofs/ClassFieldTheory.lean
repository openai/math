module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
import OAI.NumberTheory.Transcendence.Arith.CFT.Descent
import OAI.NumberTheory.Transcendence.Arith.CFT.Existence
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates

/-! # Class Field Theory -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.CFT.WeakExistence.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.WeakExistence :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.WeakExistence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Existence.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Existence :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Existence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.WeakExistence.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Full.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Full :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Full.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Existence.assembled)
