module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeTurn
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeDegree

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem haveBridge : HaveBridge := by
  let := haveRep
  exact ⟨fun {F _ _ S} _ l => {
    compatible := ⟨_, l.sender_ok⟩
    int := l.Bf_frame_int
    intInv := l.Bf_inv_int
    twist_self := fun h => l.Bf_fixed h
    twist_combine := l.fresh_combine
    combine_gauge := l.combine_frame S.rep.split
    logDet_gauge := l.gauge_deg
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications
