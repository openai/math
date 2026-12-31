module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gamma
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.GammaProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-!
# Gamma width closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

theorem gammaWidthLaw : GammaWidthLaw := by
  exact @gammaWidthBuild haveCanvasLaw spanLaw Shuttle.ticketLaw DayLaw.proved haveCastLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
