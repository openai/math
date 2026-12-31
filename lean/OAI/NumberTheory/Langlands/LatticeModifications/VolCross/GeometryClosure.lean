module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryAPI

import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.RegularGraph
import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.RegularVert

namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross

open scoped AG.Concrete

public theorem geometryLaw : GeometryLaw := by
  exact {
    graph h := h.graph h.regularGraph
    incidence R h := h.incidence R.regularVert
  }

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
