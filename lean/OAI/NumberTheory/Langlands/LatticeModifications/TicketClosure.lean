module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
import OAI.NumberTheory.Langlands.LatticeModifications.VendorIssue
import OAI.NumberTheory.Langlands.LatticeModifications.PortClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! Closure for `VendorTicket`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem ticketKit : TicketKit := by
  exact @ticketKit_of vendorKit Dust.chartKit

end OAI.NumberTheory.Langlands.LatticeModifications
