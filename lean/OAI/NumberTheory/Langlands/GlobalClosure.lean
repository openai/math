module

public import OAI.NumberTheory.Langlands.GlobalComparison
public import OAI.NumberTheory.Langlands.GlobalLocalization
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalAssembly.Result
import OAI.NumberTheory.Langlands.GlobalAssembly.Candidate

/-!
# Global Weil group theory (closure)
-/

public section

namespace OAI.NumberTheory.Langlands

attribute [local instance]
  CFT.localFormation localReciprocity CFT.globalFormation PNT.indexBound

theorem globalWeilLaws : GlobalWeilLaws := by
  exact GlobalAssembly.laws

theorem weilComparison : WeilComparison := by
  have := globalWeilLaws
  exact GlobalAssembly.comparison

theorem weilLocalization : WeilLocalization := by
  have := globalWeilLaws
  exact GlobalAssembly.localization

end OAI.NumberTheory.Langlands
