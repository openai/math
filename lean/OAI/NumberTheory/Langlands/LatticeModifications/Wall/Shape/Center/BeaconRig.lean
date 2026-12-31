module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fleet
public import OAI.NumberTheory.Langlands.CometGyre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Turntable
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-! # Wharf turntable -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [Grass.API] (c : S.Center)
open GD Pennon

abbrev wharfBase := Pennon.bridge c.wharfSq ≫ π _

lemma wharfBase_pb : IsPullback c.wharfGuest c.wharfBase c.comf c.landing := by
  rw [wharfBase,bridge_π]
  exact c.wharfSq

omit [Grass.API] in
lemma aim_field {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p]
    (y : S.uTrim 1 (CommAlgCat.of R.k K)) :
    point y ⊥ ∈ c.aim ↔ c.a.Hits (c.landing.app y) := by
  rw [aim,Set.mem_preimage,ptMap_point,c.a.tile_zeroSet R.p R.k,QC.Sec.zeroSet_field,c.a.hits_iff_heading]

omit [Grass.API] in
lemma aim_stable (w : c.Breeze) : (S.traffic 1).Stable c.aim := by
  intro z
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := pointAlgPerfect R.p z
  rw [ptMap_point,ptMap_point,c.aim_field,c.aim_field]
  exact w.hits_iff (r := e) ⟨rfl,rfl⟩

variable {c} {w : c.Breeze}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [CarrierAPI R.k] [S.Tidy]

def yardarm (r : WharfRig w) (h : c.HasGyre) : Turntable (c.cometGyre h) where
  W := c.wharf
  zariski := wharf_zar
  g := c.wharfBase
  action := r.plan
  d := Mosaic.Breeze.stamp _ w r
  u := c.wharfGuest
  turn := c.wharfBase_pb.w
  stamp := Mosaic.Breeze.stamp_pull ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
