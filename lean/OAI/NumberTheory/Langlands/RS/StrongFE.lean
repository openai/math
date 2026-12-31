module

public import OAI.NumberTheory.Langlands.StrongAPI
import OAI.NumberTheory.Langlands.RS.Endgame
import OAI.NumberTheory.Langlands.RS.Bridges
import OAI.NumberTheory.Langlands.RS.WeakFE
import OAI.NumberTheory.Langlands.RS.PairTheory
import OAI.RepresentationTheory.Langlands.FlathClosure

/-! Closure: StrongFE. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem haveStrongFE : StrongFE F := by
  have : PairTheory F := havePairTheory F
  have : HasFlath := hasFlath
  have := haveWeakFE F
  exact strongFE (discriminantLaw F)

end OAI.NumberTheory.Langlands.RS
