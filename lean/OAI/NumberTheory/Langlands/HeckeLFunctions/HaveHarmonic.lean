module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveFlow
public import OAI.NumberTheory.Langlands.HarmonicLaw
public import OAI.NumberTheory.Langlands.HeckeChar.HeckeComparison

/-!
# The harmonic spine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Wave

/-- Laws of every harmonic realization of the wave. Does **not** include the existence or
construction of a realization. -/
class HaveHarmonic : Prop extends HaveCharacter, EnoughSpectra, HaveFlow where
  law {B : Base} [B.Valid] (T : Tower B) [T.Valid]
      (H : Harmonic T.K) [Realizes H.toHilbRep] :
    HarmonicLaw H.toHilbRep
  hecke {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    HeckeChar.Comparisons T.K

-- Use the explicit H argument for HarmonicLaw.
attribute [instance] HaveHarmonic.hecke

end OAI.NumberTheory.Langlands.HeckeLFunctions
