module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TicketLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tickets
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.CloseStores

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear

theorem TicketLaw.proved : TicketLaw := by
  exact @Freight.tickets Freight.Stores.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
