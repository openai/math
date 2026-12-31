module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Blizzard
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkLaw.IceblinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Extruder
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rekindle.RekindleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! # Activation of Blizzard -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland

open Pair Illum

theorem blizzard [Serre.Available.{0}] [DG.Db.Law] [BUP.Law] : Blizzard := by
  have := IceblinkLaw.proved
  have := PowerAPI.proved
  have := DayLaw.proved
  have := sealLaw
  have := CoreLaw.proved
  have := Rekindle.proved
  exact extruder

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
