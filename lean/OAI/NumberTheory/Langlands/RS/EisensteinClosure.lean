module

public import OAI.NumberTheory.Langlands.RS.EisensteinAPI
import OAI.NumberTheory.Langlands.RS.Eis.Eisenstein
import OAI.LieTheory.Langlands.HaarClosure

public section

namespace OAI.NumberTheory.Langlands.RS

open LieTheory.Langlands

open MGL

attribute [local instance]
  haveUnipotentDHaar

theorem haveEisenstein (F : Type) [Field F] [NumberField F] : HaveEisenstein F := by
  exact Eis.haveEis

end OAI.NumberTheory.Langlands.RS
