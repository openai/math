module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteReadyAPI.KiteReady
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteSolo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteClip
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteFeed
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.GD.ApproxTransport
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.Concrete.WingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Courtyard

/-! Kite cargo closures. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG Wall
open scoped AG.Concrete

variable (R : Roster)

attribute [local instance]
  ampleAPI Grass.api chartedAPI ProjB.cellAPI

@[scoped instance] theorem hasKiteReadyAPI : KiteReadyAPI R := by
  have := chowField R.k R.p
  exact kiteReadyAPI R

@[scoped instance] theorem hasKiteAPI : KiteAPI R := by
  have := chowField R.k R.p
  have := courtyardAPI R.k
  have := Kite.gearAPI R
  apply kiteAPI
  intro _ _ _ _ _ u _ _
  exact GD.Approximable.iff u

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
