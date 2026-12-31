module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipMass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.HayLaw.Hay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Nominal
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ArenaClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure

import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CashClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weft
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tram
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tapestry
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.AG.Cup.Closure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem weightLaw [Good (pt R.k)] : S.WeightLaw := by
  exact S.cashWeight

attribute [scoped instance] weightLaw

theorem exhibitLaw : S.ExhibitLaw := by
  exact S.displayed

attribute [scoped instance] exhibitLaw

theorem changeLaw [Good (pt R.k)] : S.ChangeLaw := by
  have := angleLawTheorem R
  exact Shape.changeLaw S

attribute [scoped instance] changeLaw

theorem nominal [Good (pt R.k)] [ChartedAPI R.k] [ChartChowAPI R.k] [ChernAPI R.k] : S.Nominal := by
  have := angleLawTheorem R
  have := S.meterLaw S.street_fresh
  exact S.tapestry

attribute [scoped instance] nominal

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
