module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes

/-!
# One-motivic periods are curve periods
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups

def OneMotivicCurvePeriods : Prop :=
  IsOneMotivic.periodField ≤ Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate
