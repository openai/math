module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra
import OAI.NumberTheory.Langlands.HeckeLFunctions.SpineProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter.HaveCharacterClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.EulerData.AnalyticClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveIntegral.Integral

/-!
# Spectral spine: final assembly
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve

theorem EnoughSpectra.proved : EnoughSpectra := by
  let := HaveCharacter.proved
  let := ParamFamily.eulerTheory
  let := HaveIntegral.proved
  exact spectral_spine EulerData.spectralAnalytic (fun T => HaveIntegral.integral T)

end OAI.NumberTheory.Langlands.HeckeLFunctions
