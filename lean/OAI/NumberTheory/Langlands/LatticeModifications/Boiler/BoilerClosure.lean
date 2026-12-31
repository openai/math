module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.OnAir
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Curtain
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Rent
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.EpisodeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Probe

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

public theorem broadcastKit : BroadcastKit := by
  exact broadcast_from_api Hum.giftAPI

public theorem furnaceKit : FurnaceKit := by
  have := Custodian.episodeKit
  have := Pillar.pillarKit.{1}
  have := semiRotorKit.{0,0}
  exact furnace_from_api Hum.giftAPI Hum.rinkAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
