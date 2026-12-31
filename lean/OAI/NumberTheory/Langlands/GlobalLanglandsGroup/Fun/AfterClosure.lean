module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.After
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Functoriality
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open RepresentationTheory.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem afterResult : After F E := by
  obtain ⟨B,_,T,_⟩ := Closure.existsTower
  have := spine
  have := hasFlath
  have := hasNonarchAdmissibility
  exact after (transferTower T) result.transfer

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
