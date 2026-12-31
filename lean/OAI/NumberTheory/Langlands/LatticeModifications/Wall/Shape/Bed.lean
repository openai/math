module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Barley
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure

/-! Closure: `Shape.bedAPI_closed`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem Shape.bedAPI_closed {R : Roster} (S : Shape R) : Shape.BedAPI S := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := landAPI S
  have := Concrete.orbitLaw S
  exact Shape.bed_sound S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
