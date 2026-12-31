module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chime

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingChimeProof
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingStrike

/-! Chime closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

public theorem ringChime [Serre.Available.{0}] : Chime := by
  let : Strike := ringStrike
  exact ringChimeProof

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
