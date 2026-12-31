module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.SewProof
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProofClosure

/-! Closure: positive-plane sewing. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

theorem SewLaw.proved : SewLaw := by
  exact @sewLaw DayLaw.proved sealLaw Shuttle.ticketLaw stoveLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
