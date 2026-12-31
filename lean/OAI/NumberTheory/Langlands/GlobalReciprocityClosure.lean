module

public import OAI.NumberTheory.Langlands.GlobalReciprocity
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalAssembly.Reciprocity

/-!
# Global reciprocity theorem (closure)
-/

public section

namespace OAI.NumberTheory.Langlands

attribute [local instance]
  CFT.localFormation localReciprocity CFT.globalFormation PNT.indexBound

theorem globalReciprocity : GlobalReciprocity := by
  have := CFT.globalExistence GlobalAssembly.norm_rec
  exact GlobalAssembly.reciprocity

end OAI.NumberTheory.Langlands
