module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Audition
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close

/-! # Cast closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem haveCastLaw : CastLaw := by
  exact @audition PIT.Upper.close

end OAI.NumberTheory.Langlands.LatticeModifications
