module

public import OAI.NumberTheory.Langlands.RS.FEAPI
import OAI.NumberTheory.Langlands.RS.Mirror.Reflection
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.MGL.ThetaClosure
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.NumberTheory.Langlands.RowPoissonClosure

public section

namespace OAI.NumberTheory.Langlands.RS

open MGL

attribute [local instance]
  hasFiniteVolume haveTheta haveMirabolic

theorem haveGlobalFE (F : Type) [Field F] [NumberField F] : HaveGlobalFE F := by
  exact Mirror.haveGlobal

end OAI.NumberTheory.Langlands.RS
