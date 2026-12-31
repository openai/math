module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AdmissionTicket
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.WardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinearToleranceClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiteralRaise.LiteralProof

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped AG.Concrete Concrete

open _root_.CategoryTheory AG Space Shape

namespace Model

open Crewed

public theorem admission : Admission := by
  intro R S O T M h
  obtain ⟨L,a⟩ := h.ample
  have v : M.Valid := by
    refine ⟨h.layer,h.charted,⟨?_,a.separated,h.closed⟩,h.iso,h.dense⟩
    intro _ _ _ _ _ sq y
    obtain ⟨_,b⟩ := y.exists_ample
    obtain ⟨_,c⟩ := ((a.base sq).eventually_ample b).exists
    exact (h.charted.pullback y.charted h.layer.charted sq).perfectQP c
  refine ⟨v,v.tolerance,fun n => ?_⟩
  have x := v.nice n a
  exact ⟨x,x.climate.bare,x.climate.bareR⟩

public theorem autoMap : AutoMap := by
  intro R S O P T f hf M L x y g hg
  obtain ⟨eqv,a,rfl,rfl⟩ := AirAPI.map y x hf hg
  exact ⟨a,rfl,rfl,eqv⟩

public theorem literal : Literal := by
  intro R
  have : ChowField R.k := chowField _ R.p
  intro S D O r
  exact LiteralRaise.run admission r

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
