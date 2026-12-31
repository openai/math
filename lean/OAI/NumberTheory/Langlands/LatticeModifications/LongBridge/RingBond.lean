module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Bond

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Yearbook
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingChime
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingStrike

/-! Bond closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

public theorem ringBond [Serre.Available.{0}] : Bond := by
  let : Chime := ringChime
  let : Strike := ringStrike
  exact bond_of

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
