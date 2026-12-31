module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ZerosClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward

/-! Geometric divisor comparison. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

/-- P6 `ze:main`, `ze:isobars`, `ze:determinant` on the Euler-data side. See also grand RH
for the harmonic multiplicities. -/
theorem ze {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    Ze T.K ι := by
  have := EnoughSpectra.proved
  have := weak T
  have := twist T
  exact _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ze T.K ι

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
