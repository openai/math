module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.AG.GD.Map.Bead
public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher

/-!
# Packaging the generic bead criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

structure Ice (N : Node k) {X : Space k} {G : GD X} {f : N.space ⟶ X} (F : GD.Map N.gd G f) :
    Prop where
  floor : N.gd.Floor
  obj : PerfectQP X
  arr : PerfectQP G.arr
  approx : G.Approximable p
  smooth : ∃ d, SmoothModel p X d
  bead : F.Bead N.cap

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

variable (k) in
class FireAPI : Prop where
  heat {N M : Node k} {X Y : Space k} {G : GD X} {H : GD Y}
      {f : N.space ⟶ X} {F : GD.Map N.gd G f} {g : M.space ⟶ Y} {D : GD.Map M.gd H g}
      (lo : N.Ice p F) (hi : M.Ice p D) {a : M.Map N} {e : a.Strict}
      (h : ((M.capIncl.trans a.map).trans F).Temple) :
      EO.Calibrates a.map e

lemma fireAPI [Orientation k]
    [BranchGeometryAPI k] [ChartedAPI k]
    [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]
    [ChargeAPI k] [WK.StackAPI k] [AmpleAPI]
    [EOCalibrationAPI k] [EOShellAPI k] [GD.ThinsAPI k] :
    FireAPI k p where
  heat {N M} _ _ _ _ _ _ _ _ lo hi _ _ h := by
    obtain ⟨_,s⟩ := hi.smooth
    exact lo.bead.calibrate lo.obj lo.arr lo.approx N.closed (hi.bead.smooth hi.obj s)
      (hi.floor.airy.arr hi.floor.chart).1 hi.floor.flat
      (hi.floor.thins M.closed M.stable) h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
