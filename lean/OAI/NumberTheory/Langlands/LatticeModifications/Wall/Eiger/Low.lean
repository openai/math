module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.CodaBase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger

variable {R : Roster}

open AG
open scoped AG.Concrete
attribute [local instance] chartedAPI landAPI
open scoped LatticeModifications.Concrete

public theorem rockAPI_closed (S : Shape R) : RockAPI S := by
  have := floatAPI R.toGround
  exact rockAPI

public theorem loftAPI_closed (S : Shape R) : LoftAPI S := by
  have := floatAPI R.toGround
  have := vistaAPI_closed S
  have := terrainAPI (S := S)
  exact loftAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger
