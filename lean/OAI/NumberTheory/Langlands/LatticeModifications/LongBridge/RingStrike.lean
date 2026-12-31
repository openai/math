module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingStrikeProof

/-! Strike closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

public theorem ringStrike [Serre.Available.{0}] : Strike := by
  exact ringStrikeProof

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
