module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw

import OAI.NumberTheory.Langlands.LatticeModifications.ScreenProof
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring

/-! # Activation of ScreenLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem ScreenLaw.proved : ScreenLaw := by
  have := Spring.cast
  have := Spring.canvas
  exact screenLaw

end OAI.NumberTheory.Langlands.LatticeModifications
