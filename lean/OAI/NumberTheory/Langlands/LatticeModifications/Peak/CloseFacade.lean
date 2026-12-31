module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade

import OAI.NumberTheory.Langlands.LatticeModifications.Peak.PodiumProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.ClimbProof
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.FacadeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.PeakClosure

/-! Facade closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

attribute [local instance]
  Lab.bookLaw
  Collapse.rateTheorem
  Price.initialAPI_closed
  BUP.law_closed
  Price.peakAPI

public theorem PodiumLaw.proved : PodiumLaw := by
  exact podium_proof

public theorem ClimbLaw.proved : ClimbLaw := by
  exact climb_proof

public theorem Facade.Law.proved : Facade.Law := by
  have := PodiumLaw.proved
  have := ClimbLaw.proved
  exact Facade.assembly

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
