module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Crest
import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Finale
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Twins
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Rent
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.EpisodeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Probe

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

public theorem crestKit : CrestKit := by
  have := Custodian.episodeKit
  have := Pillar.pillarKit.{1}
  have := semiRotorKit.{0,0}
  have := Mirror.boardKit
  exact crest_from_api Hum.giftAPI Hum.rinkAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
