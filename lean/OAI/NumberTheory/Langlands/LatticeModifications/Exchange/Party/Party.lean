module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty

import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Day

/-! Closure of Party API. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

theorem partyAPI : PartyAPI := by
  exact ⟨fun h => spike h, fun h => round_party h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
