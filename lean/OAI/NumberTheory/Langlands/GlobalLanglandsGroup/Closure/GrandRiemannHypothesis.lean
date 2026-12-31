module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Centering
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Flow
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Grand
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.CompletedFunctions
import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CenterProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GrandProof

/-! Modes and GRH, for any harmonic realization; in particular, on heights. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open FundamentalCurve HeckeLFunctions

attribute [local instance] enoughLocal

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem centering : Centering T.K ι := by
  have := spine
  exact _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.centering T.K ι (forward T)

variable (H : Harmonic T.K) [r : Wave.Realizes H.toHilbRep]
include r

theorem grand : Grand H.toHilbRep ι := by
  have := weak T
  have := twist T
  have := HaveHarmonic.proved
  have := HaveHarmonic.law T H
  exact _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.grand H (ze T ι) EnoughSpectra.analytic

theorem flowModes : FlowModes H ι := by
  have := HaveHarmonic.proved
  have := HaveHarmonic.law T H
  exact _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.flowModes H ι EnoughSpectra.analytic

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
