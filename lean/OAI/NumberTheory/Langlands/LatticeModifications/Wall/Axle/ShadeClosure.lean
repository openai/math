module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Canopy

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Shape

public theorem shadeLaw {R : Roster} (S : Shape R) : ShadeLaw S := by
  have : OrbitLaw S := Concrete.orbitLaw S
  have : ChartDimAPI R.k := chartDim _
  have : CrossingLaw S := Concrete.crossingLaw S
  have : BedAPI S := bedAPI_closed S
  exact abundant_of_orbit

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
