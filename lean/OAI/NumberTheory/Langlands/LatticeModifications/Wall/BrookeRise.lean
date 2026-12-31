module

public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.Slip
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.TetherComp
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# The special-fibre cycle transform for level raising
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R}

namespace Layer.Map

variable {O P : Layer S} (f : P.Map O)

lemma spBase_comm : P.spBase ≫ S.forget f.le = f.sp ≫ O.spBase := by
  ext A x
  exact (f.base _).symm

variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]

/-- Special-fibre transform for a change of layer. -/
def spTether (β : Op (S.forget f.le)) : Cup.Tether f.sp :=
  .slip f.spBase_comm β

end Layer.Map

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

/-- Normalization convention on a raising orientation. -/
structure Shape.RiseOp (S : Shape R) {l m : ℕ} (h : (m : ℕ∞) ≤ l)
    (β : Op (S.forget h)) : Prop where
  degree : β.HasDegree (S.overhead m - S.overhead l)
  eval [NeZero m] [NeZero l] :
    ((S.atlasOp m).chain β).eval (ptClass _) = (S.atlasOp l).eval (ptClass _)

/-- Dimension control, validity and the `spTether` formula. -/
structure Layer.Map.Rises {O P : Layer S} (f : P.Map O) : Prop where
  room : Cup.Tether.Room f.sp (S.overhead O.level - S.overhead P.level)
  valid {β : Op (S.forget f.le)}
    (hb : β.HasDegree (S.overhead O.level - S.overhead P.level)) :
    (f.spTether β).Valid (S.overhead O.level - S.overhead P.level)
  via {X Y W : Space R.k} {a : Y ⟶ P.sp} {b : X ⟶ O.sp} {r : Y ⟶ X}
    (s : IsPullback a r f.sp b) (hx : Charted X)
    {u : W ⟶ S.atlas P.level} {v : W ⟶ X}
    (t : IsPullback u v (S.forget f.le) (b ≫ O.spBase)) (i : Y ⟶ W)
    (e : i ≫ u = a ≫ P.spBase) (w : i ≫ v = r) :
    MiniEtale i ∧
    ∀ {β : Op (S.forget f.le)}
      (_ : β.HasDegree (S.overhead O.level - S.overhead P.level))
      {n m : ℤ}, DimLE X n → n - m = S.overhead O.level - S.overhead P.level →
      ∀ z : ECy X n, (f.spTether β).app s m z = ECy.pull i (ECy.cap (β.base t) m z)

/-- Geometry interface for the special-fibre cycle transforms.
No special equivariant or weight claims here. -/
class RiseAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] : Prop where
  rises {S : Shape R} {O P : Layer S} (f : P.Map O) (ho : O.Valid) (hp : P.Valid)
    (hm : 0 < O.level) : f.Rises
  raw {S : Shape R} {O : Layer S} (ho : O.Valid) (hm : 0 < O.level) :
    Charted O.sp ∧ MiniEtale O.spBase ∧ Cup.Tether.Room O.spBase 0 ∧
      (Cup.Tether.etale O.spBase).Valid 0

alias Layer.Map.rises := RiseAPI.rises

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
