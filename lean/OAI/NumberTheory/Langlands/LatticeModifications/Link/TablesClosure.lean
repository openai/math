module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tables

import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Harness
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall

attribute [local instance] AG.properDescent AG.chartedAPI

variable {R : Roster}

theorem tablesLaw (S : Shape R) : TablesLaw S := by
  exact Victuals.Poly.tablesLaw R.toGround.isAffine_line (fun l => S.atlas_affine l)
    (R.toGround.meadow_perfectQP _).charted

theorem harnessLaw (S : Shape R) (seats : ∀ j, Nonempty (S.Seat j)) :
    HarnessLaw S := by
  exact Victuals.Poly.harnessLaw seats

end OAI.NumberTheory.Langlands.LatticeModifications.Link
