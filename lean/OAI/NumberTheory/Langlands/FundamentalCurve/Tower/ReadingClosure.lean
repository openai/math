module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Reading
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter.HaveCharacterClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveFlow.Flow
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReadingTower

/-!
# Harmonic readings in each tower
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped ED.Standard

attribute [local instance] HaveCharacter.proved

theorem readingLaw {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    Reading.Law T.harmonic := by
  let := HaveFlow.proved
  exact reading T T.harmonic

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
