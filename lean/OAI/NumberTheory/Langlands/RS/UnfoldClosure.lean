module

public import OAI.NumberTheory.Langlands.RS.UnfoldAPI
import OAI.NumberTheory.Langlands.RS.Open
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.MGL.ThetaClosure

public section

namespace OAI.NumberTheory.Langlands.RS

open MGL

attribute [local instance]
  hasFiniteVolume haveTheta

theorem haveUnfolding (F : Type) [Field F] [NumberField F] : HaveUnfolding F := by
  exact unfolding

end OAI.NumberTheory.Langlands.RS
