module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance.Fairway
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance.FairwayProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem fairway : Clearance.Law := by
  have := PIT.Forge.DialLaw.proved
  exact Teller.Clearance.law

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
