module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel
public import OAI.NumberTheory.Langlands.AG.Functor
import OAI.NumberTheory.Langlands.AG.AbsUnit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Skiff.Valid.Coords
import OAI.NumberTheory.Langlands.AG.ChowBuild

/-!
# Bare current compatibility proof
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

theorem runsAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] [BrookeAPI R]
    [ChartedAPI R.k] [Bay R] [ChartChowAPI R.k]
    [FlatBasic R.k] [EtaleModelAPI R.k] [QPFlatAPI R.k] :
    RunsAPI R where
  runs {S O} _ {M W} h := by
    intro U u hu hg
    rw [h.facts.eval hu hg]
    let X := R.line ×ₛ S.atlas O.level
    have hx : PerfectQP X := Bay.strand ..
    have hp : PerfectQP (pt R.k) := .pt R.p
    have hr := hx.rep hp.charted (toPt _)
    have hy : PerfectQP (X ×ₛ pt R.k) := hr (prod.isPullback ..) hp
    have hf := (hu.domain.bsmooth hy (h.chart_coords hu hg Bay.generic).etale).flat
    have e := boxOp_unit_chain (prod.isPullback _ (pt R.k)) O.totalWaterOp
      (hr.brep hx.charted hp.charted) hf
    exact congrArg (fun a : AbsOp U => a.eval (ptClass _)) e

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
