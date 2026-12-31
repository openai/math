module

public import OAI.NumberTheory.Langlands.LatticeModifications.Upwind
import OAI.NumberTheory.Langlands.LatticeModifications.CrossAir
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure

/-! # Upwind closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem haveUpwindLaw : UpwindLaw := by
  obtain ⟨_,_,w⟩ := PIT.sail_forth
  exact @crossAir PIT.bareHand _ w

end OAI.NumberTheory.Langlands.LatticeModifications
