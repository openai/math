module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent

/-!
# Geometric inputs for mosaic calibration

`Gilt` asks that in the sp specialization of the model, the charges
on the marked wing correspond exactly to the codex. In particular, a
cycle and diagram suited for Exhibit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
open _root_.CategoryTheory AG Space GD

variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
variable [ChartChow R.k] [Good (pt R.k)]

variable (L : c.Latch T n)

/-- The marked-wing's framed dimension index. -/
abbrev size : ℤ := S.overhead L.level + S.dim

structure Gilt (P : c.Codex) where
  fits : S.Fits 1 L.level
  u : L.cloak.Q.space ⟶ P.X
  sq : IsPullback L.cloak.Q.map u (S.bridge fits) P.g
  act : L.cloak.Q.gd.Map P.gd u
  arr : L.cloak.Q.gdMap.arr ≫ (S.bridgeMap fits).arr = act.arr ≫ P.port.arr
  tip : linePull act P.tip = linePull L.cloak.q_equivariant.map L.tip
  y : ECy L.cloak.Q.space L.size
  eval [NeZero L.level] :
    ECy.eval (𝟙 _) y = ((S.atlasOp _).thenAs
      (P.op.base (sq.paste_vert P.sq).flip)
      (show _ = toPt L.cloak.Q.space from rfl)).eval (ptClass _)

  dim : DimLE L.M.special.space L.size
  θ : L.M.farm.Current S.dim
  push : ECy.push L.M.map θ = (Layer.plain S L.level).streamWater
  clip : ECy.clip (Set.range (ptMap L.cloak.q)) (L.M.farm.deposit S.dim θ) =
    ECy.push L.cloak.q y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
