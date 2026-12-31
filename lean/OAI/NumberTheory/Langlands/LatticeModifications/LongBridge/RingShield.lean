module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Shield

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingShieldProof

/-! Shield closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

public theorem ringShield [Serre.Available.{0}] : Shield := by
  exact ringShieldProof

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
