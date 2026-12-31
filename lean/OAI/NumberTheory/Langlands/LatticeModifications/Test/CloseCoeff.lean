module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Coeff
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CoeffProof
import OAI.NumberTheory.Langlands.LatticeModifications.Test.FareCheckpoint
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof

/-!
# Coefficient changes
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

attribute [local instance]
  Lab.bookLaw Price.brody_closed BUP.law_closed Price.initialAPI_closed

theorem coeffLaw : CoeffLaw := by
  obtain ⟨_,_,_,_,_,_⟩ := fare_checkpoint
  exact coeff

end OAI.NumberTheory.Langlands.LatticeModifications.Test
