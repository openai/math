module

public import OAI.NumberTheory.Langlands.WireRealization
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.WireRealizationProof
import OAI.CategoryTheory.Langlands.ExtensionProof
import OAI.Logic.Langlands.RealizationClosure
import OAI.CategoryTheory.Langlands.DensityClosure

/-!
# Closure: HasWireRealizations, HasWireExtensions
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands Logic.Langlands

theorem HasWireRealizations.proved : HasWireRealizations := by
  exact @hasWireRealizations tensorRealization hasRealizations

theorem HasWireExtensions.proved : HasWireExtensions := by
  exact @hasWireExtensions tensorExtension denseExtensions

end OAI.NumberTheory.Langlands
