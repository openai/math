module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Smith

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch.SmithProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningMake
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ModelClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem smithAPI (R : Roster) : SmithAPI R := by
  exact @Arch.proof R (AG.Concrete.hasHeightModelAPI _)
    (AG.chartedAPI _) (lining R) landAPI Crewed.swayAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
