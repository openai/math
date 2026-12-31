module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Blink
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Twinkle

/-! # Wiring: Blink -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  snapLaw

theorem blink : Blink := by
  exact EyeYear.blinkProof

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
