module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pencil
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-! # Detection on the slot glass -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

class SmokeAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] : Prop where
  glass {S : Shape R} {r : S.Rattle} (z : r.Hot) {m l : ℕ} [NeZero l]
    [Good (S.atlas l)] (k : S.Fits m l)
    {X : Space R.k} {i : X ⟶ z.glass m} {p : X ⟶ S.atlas l}
    (s : IsPullback i p (pb.snd ..) (S.run k))
    {α β : Op (pb.snd (z.pane m) (z.chute m))} :
    α.HasDegree 0 → β.HasDegree 0 →
      α.act s ((S.atlasOp l).eval (ptClass _)) =
      β.act s ((S.atlasOp l).eval (ptClass _)) →
    α = β

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
