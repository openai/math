module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveFlow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Reading
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingProof

/-!
# Satake reading law on the Tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

/-- In particular with `H = T.harmonic` (`Harmonic`). -/
instance reading [HaveCharacter] [HaveFlow]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (H : Harmonic T.K) [Wave.Realizes H.toHilbRep] : Reading.Law H :=
  Reading.law H

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
