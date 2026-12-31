module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Primed

import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Year
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Response
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.CloseCol
import OAI.NumberTheory.Langlands.RotorKit

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
open Supply Vacuum

public theorem lagoonLaw : LagoonLaw := by
  have := couple
  have := colKit
  have : RotorKit.{0,0} := rotorKit
  have := ResponseLaw.proved
  exact Lagoon.make

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
