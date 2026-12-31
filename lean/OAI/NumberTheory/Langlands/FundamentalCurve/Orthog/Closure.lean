module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Orthog.Field
public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.PNT.Osc

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Orthog

open HeckeLFunctions

attribute [local instance] EnoughSpectra.proved

theorem firstTraces {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    FirstTraces T.K ι := by
  let := PNT.oscPNT
  exact from_pnt EnoughSpectra.analytic

end OAI.NumberTheory.Langlands.FundamentalCurve.Orthog
