module

public import OAI.NumberTheory.Langlands.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vista
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plain
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger

variable {R : Roster}

open AG
open scoped Concrete
attribute [local instance] chartedAPI

public theorem floatAPI (G : Ground) : FloatAPI G := by
  exact Wall.floatAPI G

public theorem vistaAPI_closed (S : Shape R) : VistaAPI S := by
  exact Wall.vistaAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger
