module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Spotting
public import OAI.NumberTheory.Langlands.LatticeModificationsFan
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception
import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Illuminate
import OAI.NumberTheory.Langlands.FanProof
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.ReceptionProof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance] haveLocale haveTrajectory

public theorem spotting : Pin.Spotting := by
  have := haveBridge
  exact Pin.illuminate

public theorem haveFans' : HaveFans := by
  have := haveRep
  exact haveFans

namespace Campaign

public theorem haveLandings' : HaveLandings := by
  exact haveLandings

end Campaign
end OAI.NumberTheory.Langlands.LatticeModifications
