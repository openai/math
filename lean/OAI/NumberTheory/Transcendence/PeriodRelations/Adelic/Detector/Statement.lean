module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Uniformity
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GenericPeriods
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.ApproximationCriterion
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Quotients

/-!
# Variable detector theorem statement (internal)

Provides a class capturing generic affine periods at almost every endpoint,
closed under some operations, with detector hardware. Not claiming any
particular intermediate statement from the manuscript; see Detector.Plan.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

def Provision : Prop :=
  ∃ V : PackPred, Capture V ∧ PackAlgebra V ∧ QuotientClosed V ∧
    ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (P : Pack n), V P → Detects P

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
