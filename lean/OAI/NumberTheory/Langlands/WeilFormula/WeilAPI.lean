module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs

/-!
# Weil's explicit formula: API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

/-- Statement of Weil's explicit formula, for an L-function admitting
continuation, functional equation and growth of order at most one.
No hypothesis on the location of the gamma shifts. -/
class WeilFormula : Prop where
  formula {F : Type} [Field F] [NumberField F] {D : EulerData F}
    (hc : D.HasContinuation) {ε : ℂˣ} (he : D.HasFE ε)
    (hq : D.completed.QuotOrderOne)
    {h : ℝ → ℂ} (ht : IsWeilTest h) :
    HasSum (fun z : ℂ ↦ D.completed.ord z * laplace h (z - 1/2)) (-D.trace h)

end OAI.NumberTheory.Langlands
