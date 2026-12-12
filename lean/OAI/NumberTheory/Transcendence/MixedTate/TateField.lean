module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period

/-!
# Mixed Tate period field and ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys.Pred

abbrev RT := IsMixedTate.periodRing

abbrev FT := IsMixedTate.periodField

lemma RT_eq : RT = MixedTateGen.periodRing :=
  periodRing_generate _

lemma FT_eq : FT = MixedTateGen.periodField :=
  periodField_generate _

end OAI.NumberTheory.Transcendence.MixedTate
