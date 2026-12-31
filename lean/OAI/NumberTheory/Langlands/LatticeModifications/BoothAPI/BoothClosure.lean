module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
import OAI.NumberTheory.Langlands.LatticeModifications.PrintRun
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-!
# Booth closure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG Author Emission

public theorem BoothAPI.proved : BoothAPI := by
  have : BookLaw := BookLaw.proved
  have : SealLaw := sealLaw
  have := DayLaw.proved
  have := printLaw
  have := bareDepotLaw
  have := themeGrow
  have := Supply.standardLaw
  exact BoothAPI.build (Rush.tempo_valid Supply.StandardLaw.main_valid)
    (fun K _ n => (bareLaw K n).toBasicLaw)

end OAI.NumberTheory.Langlands.LatticeModifications
