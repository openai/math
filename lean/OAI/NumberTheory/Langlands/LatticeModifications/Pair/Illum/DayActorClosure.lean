module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Actors
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

theorem dayActor_proved : DayActor := by
  have := PIT.keystoneLaw
  have := PIT.bareHand
  have := PIT.Forge.burstLaw
  have := PIT.openWater
  have club : DayClub := ⟨fun h => ⟨_, (PIT.KeystoneLaw.kept h.age.choose_spec.keystone).flat⟩⟩
  exact @dayActor CoreLaw.proved haveCastLaw club DayLaw.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
