module

public import OAI.NumberTheory.Langlands.PNT.ChebStep.Price
import OAI.NumberTheory.Langlands.PNT.ChebStep.PriceBound
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.RamificationClosure

/-!
# Pricing closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

attribute [local instance] globalReciprocity localReciprocity localRamificationLaw

theorem pricedReciprocity : ChebStep.PricedReciprocity := by
  exact ChebStep.priced

end OAI.NumberTheory.Langlands.PNT
