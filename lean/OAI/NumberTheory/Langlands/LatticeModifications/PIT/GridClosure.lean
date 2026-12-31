module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Day

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem gridLaw [DG.RoofLaw] : GridLaw := by
  exact Grid.Noon.law

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
