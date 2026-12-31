module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slipstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Minted.AreaProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.RunsProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.SlipstreamProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.TitheProof
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Cup.Closure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG Space
open scoped AG.Concrete

variable (R : Roster)

public section

@[scoped instance]
theorem brookeAPI : BrookeAPI R := by
  have : TitheAPI R := Farm.Fertile.tithe
  exact Brooke.brookeAPI

@[scoped instance]
theorem runsAPI : RunsAPI R := by
  exact Brooke.runsAPI R

@[scoped instance]
theorem areaAPI : AreaAPI R := by
  exact Farm.Crop.Minted.API (fun _ _ _ => NormalP.openImm)

@[scoped instance]
theorem slipstreamAPI : SlipstreamAPI R := by
  exact Brooke.slipstreamAPI

@[scoped instance]
theorem brookeBay : Brooke.Bay R := by
  infer_instance

end
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
