module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Career
import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board.Agency
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.DynoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.StageClosure

/-! Career closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

attribute [local instance] haveLocale Wall.Bunker.estateAPI
attribute [local instance] springAPI cableKit DayLaw.proved Author.printLaw
attribute [local instance] Supply.Vacuum.VacuumKit.proved Cuisine.Quest.license stageKit

public theorem careerLaw : CareerLaw := by
  exact {
    agency _ := BoxOffice.Board.agency
    opening := Listed.opening
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
