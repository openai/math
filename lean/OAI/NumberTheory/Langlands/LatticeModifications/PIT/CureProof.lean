module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Basic.Bend

/-! # Clearing into the relief cone -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem cureAPI [Upper.Theorem] : CureAPI where
  vanish {_ _ _} _ {_ e _ d} s t := by
    intro T h rd c
    rw [h.bends.relief c.1]
    exact Upper.Theorem.cure rd c s t rfl (e.lean t (-d)).ok

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
