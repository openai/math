module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipMass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MassProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure

/-!
Arena closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem auxSliceLaw (R : Roster) : AuxSliceLaw R := by
  exact prove_auxSliceLaw R

attribute [scoped instance] auxSliceLaw

theorem arenaLaws (R : Roster) : ArenaLaws R := by
  exact prove_arenaLaws R

attribute [scoped instance] arenaLaws

theorem dockOrientLaws (R : Roster) : DockOrientLaws R := by
  exact prove_dockOrientLaws R

attribute [scoped instance] dockOrientLaws

theorem shipMassLaw (R : Roster) : ShipMassLaw R := by
  exact prove_shipMassLaw R

attribute [scoped instance] shipMassLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
