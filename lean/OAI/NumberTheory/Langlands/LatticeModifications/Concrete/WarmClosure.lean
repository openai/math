module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RimProof
import OAI.NumberTheory.Langlands.AG.Concrete.TempleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OvenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Fire
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ThinsClosure
import OAI.NumberTheory.Langlands.AG.Concrete.CalibrationClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ShellClosure

/-!
# Concrete reel closure: warmth

-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall
open scoped AG.Concrete

attribute [local instance]
  chartedAPI wrapAPI landAPI scanAPI
  Mint.Node.fireAPI Net.stackClosure

variable (R : Roster)

scoped instance : TempleReel R := by
  have := chowField R.k R.p
  exact templeReel

scoped instance : ReelWarm R := by
  have := chowField R.k R.p
  exact reelWarm

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
