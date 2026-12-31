module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.EpochLaw.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Trial
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.OrbClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.PolarClosure

/-!
# Closure for Century palettes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

theorem EpochLaw.proved : EpochLaw := by
  have := Pair.ValueAPI.proved.{1,1}
  have := Pair.PlotAPI.proved.{1,1,1}
  have := trialAPI.{1,1}
  have := Pair.Illum.CoreLaw.proved
  have := Pair.Illum.orbAPI
  have := Lab.BookLaw.proved
  have := sealLaw
  have := XP.haveService
  have := Permafrost.polar
  exact epochLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
