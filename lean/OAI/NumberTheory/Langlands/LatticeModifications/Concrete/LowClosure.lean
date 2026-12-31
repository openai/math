module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watch

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEcho
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shipyard
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

variable {R : Roster} (S : Shape R)

theorem tidy : S.Tidy := by
  exact S.neat

attribute [scoped instance] tidy

theorem echoLaw : S.EchoLaw := by
  exact S.echoLaw

attribute [scoped instance] echoLaw

theorem sirenLaw : S.SirenLaw := by
  exact S.sirenLaw

attribute [scoped instance] sirenLaw

theorem watch : S.Watch := by
  intro K _ _ _ x
  exact S.watch_field K x

theorem portLaw : S.PortLaw := by
  exact S.prove_portLaw

attribute [scoped instance] portLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
