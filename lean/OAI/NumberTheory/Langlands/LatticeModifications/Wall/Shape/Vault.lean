module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClimeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.FiberClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.CodaBase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Low

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open scoped AG.Concrete Concrete

attribute [local instance]
  bedAPI_closed
  rateAPI_closed
  Eiger.vistaAPI_closed
  Eiger.loftAPI_closed

public theorem vaultAPI_closed {R : Roster} (S : Shape R) : S.VaultAPI := by
  exact vaultAPI arborLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
