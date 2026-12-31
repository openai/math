module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic

/-!
# Spectral law for the harmonic representation from heights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED HeckeLFunctions

variable [Division] [HaveHeightSpectrum] [HaveHarmonic]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

instance : HarmonicLaw T.heightRep := HaveHarmonic.law T T.harmonic

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
