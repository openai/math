module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stock

/-!
# Which phase carriers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

/-- Criterion for labeling. -/
def Casting (L : T.canvas.Lab) :=
  (∀ {i u}, L.Stock i u ↔ Stock T i u) ∧
    ∀ {S e}, L.reg S e ↔ Shown T.canvas S e

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
