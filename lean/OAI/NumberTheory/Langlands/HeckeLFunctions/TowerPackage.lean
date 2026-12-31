module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Package

/-!
# Headline spectral theorems over every tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Wave EulerData

variable [HaveHarmonic]

theorem tower_package (he : DeterminantEtaTheorem)
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (H : Harmonic T.K) [Realizes H.toHilbRep] :
    SpectralPackage H :=
  letI := HaveHarmonic.law T H
  package H EnoughSpectra.analytic he

end OAI.NumberTheory.Langlands.HeckeLFunctions
