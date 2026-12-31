module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Layout
import OAI.NumberTheory.Langlands.LatticeModifications.Forge
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

public theorem haveLayout : HaveLayout := by
  apply haveLayout_of_ahead
  intro F _ _ S p l q
  exact FieldSetup.Scope.Quake.Anvil.ahead q

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
