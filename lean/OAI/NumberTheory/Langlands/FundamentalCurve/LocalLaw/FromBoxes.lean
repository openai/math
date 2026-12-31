module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BoxLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses

/-! Interface: slit array laws from boxes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open _root_.MeasureTheory Set Topology

/-- Inputs to the local laws from finite-box hypotheses. -/
structure FromBoxes : Prop where
  finite (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (F : BoxFamily D) : FiniteHyp D →
    (vol (D := D)).IsInvInvariant → lam {(1 : D)} = 0 →
    GoodBoxFamily F → ∃ E : Experiments D, E.Ordinary ∧ E.Branched ∧ E.Adaptive
  real (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (F : BoxFamily D) : RealHyp D →
    (vol (D := D)).IsInvInvariant → lam {(1 : D)} = 0 →
    GoodBoxFamily F → ∃ E : Experiments D, E.Ordinary ∧ E.Contact ∧ E.Adaptive

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
