module

public import OAI.NumberTheory.Transcendence.MixedTate.MZVField
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-! A direct period field inclusion for MZV. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def MZVCurve : Prop := mzvField ≤ Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate
