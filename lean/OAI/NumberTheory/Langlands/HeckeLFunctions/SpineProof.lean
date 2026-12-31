module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic
public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Integral
import OAI.NumberTheory.Langlands.FromWave
import OAI.NumberTheory.Langlands.EulerBounds
import OAI.NumberTheory.Langlands.HeckeLFunctions.Uniform
import OAI.NumberTheory.Langlands.Divisor
import OAI.NumberTheory.Langlands.HeckeChar.ComparisonProof

/-!
# Assembly of spectral and harmonic spines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Wave EulerData

/-- Spectral results from the character and integrality results,
without requiring a harmonic realization. -/
theorem spectral_spine [HaveCharacter] [ParamFamily.EulerTheory]
    (ha : SpectralAnalyticTheorem)
    (hi : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], Integral T.K) :
    EnoughSpectra where
  spectra T _ :=
    letI := hi T
    hasSpectra_of_wave T.K
  bounds T _ := eulerBounds T.K
  uniform T _ := uniformLaw T.K
  analytic := ha

theorem comparisons [EnoughParam] [LocalReciprocity] [LocalRamificationLaw]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    HeckeChar.Comparisons T.K where
  comparison ι χ hχ :=
    HeckeChar.comparison T.K ι χ hχ
      (fun v => LocalRamificationLaw.classGeom_upper v.Comp)

/-- The harmonic spine from the spectral spine. -/
theorem harmonic_spine [EnoughSpectra] [HaveCharacter] [HaveFlow]
    [LocalReciprocity] [LocalRamificationLaw] :
    HaveHarmonic where
  law _ _ H _ := H.harmonicLaw
  hecke T _ := comparisons T

end OAI.NumberTheory.Langlands.HeckeLFunctions
