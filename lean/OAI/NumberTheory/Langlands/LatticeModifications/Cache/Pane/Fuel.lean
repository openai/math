module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.PacketBound
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Ray
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.Price.Continuation
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-! Power and price connectivity from Studio validity. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]
    [CanvasLaw] {d} (v : (bill x U F m).studio.Valid F.cone d)
    {D : Gleaner x U m} (g : D.Good 1)
include v

theorem direct {z} (hz : z ∈ F.cone.tube) :
    ((venue x U F m).P.price z).DirectComplete :=
  (v.ready.complete .direct hz).direct trivial

include g

theorem linkage : Linkage (venue x U F m) := by
  intro z hz z' hz'
  obtain ⟨_,c⟩ := Price.exists_close (test x U F m).cone.convex_tube.isPreconnected
    (v.priced g).bench.cont (v.inside hz) (v.inside hz')
  have h := v.look .direct g
  exact ((DMap.shows_one.mp (h.shows hz)).close (DMap.shows_one.mp (h.shows hz')) c).mapBounded

theorem fuel [Test.OperatorLaw] {hot} (t : (test x U F m).Tail hot)
    {z} (hz : z ∈ F.cone.tube) :
    Aura ((venue x U F m).P.price z) D.metal.price (look x U F m D).rep hot := by
  have b := DMap.shows_one.mp ((v.look .direct g).shows hz)
  have ht := v.inside hz
  refine ⟨direct v hz,g.metal.complete,⟨_,v.rich⟩,flint v.rich t,?_,
    _,z,ht,b,(v.priced g).complete ht⟩
  intro i
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  exact b.mapBounded.trans (v.rich.vertex_bounded _ g.metal.complete ht i)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
