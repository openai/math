module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.AG.VReal
public import OAI.NumberTheory.Langlands.AG.Cup.Stage

/-!
# A stage over the arena for mosaic cost
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open _root_.CategoryTheory AG Space GD

variable {R : Roster} {S : Shape R} (c : S.Center)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

structure Codex where
  Z : Space R.k
  f : Z ⟶ S.arena
  op : Op f
  pqp : PerfectQP Z
  proper : PQPProper f
  degree : op.HasDegree 0
  dim : DimLE Z S.dim
  slim : ∃ (Y : Space R.k) (a : Z ⟶ Y) (b : Y ⟶ S.arena),
    PerfectQP Y ∧ DimLE Y c.tileDim ∧ a ≫ b = f
  ray : RA Z
  X : Space R.k
  g : X ⟶ S.trim 1
  w : X ⟶ Z
  sq : IsPullback g w (S.leave _) f
  gd : GD X
  port : gd.Map (S.street _) g
  cart : Cup.Cart port
  tip : gd.lineR
  stain : gd.stain tip = RA.pull w ray

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
