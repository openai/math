module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Dispatch
import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Launched.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingBond

/-! Dispatch kit closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

public theorem dispatchKit [Serre.Available.{0}] : DispatchKit := by
  let : LongBridge.Bond := LongBridge.ringBond
  refine ⟨fun v T => fun money ci basic aura parity g => ?_⟩
  exact g.deliver money ci basic aura parity g.loose.saddle.nn_x g.loose.saddle.nn_y

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
