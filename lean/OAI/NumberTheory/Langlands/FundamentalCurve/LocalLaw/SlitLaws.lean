module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output

/-!
# Finite and real contact results from abstract slit array laws

P2. The array laws are isolated in `Edges` and `Adaptive`.
`Hypotheses` contains the inputs on the group and measure, in particular
at infinity the extra input from projecting to the Artin level for ℚ(i).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Abstract finite contact law (`fc:localu:finite`). -/
def FiniteSlitLaw : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (E : Experiments D),
    FiniteHyp D → E.Ordinary → E.Branched → E.Adaptive → FiniteLaw D

/-- Abstract archimedean contact bound (`fc:localu:real`). -/
def RealSlitLaw : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (E : Experiments D),
    RealHyp D → E.Ordinary → E.Contact → E.Adaptive → RealBound D

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
