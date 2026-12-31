module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow

/-! Dimension inputs for Room. -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

/-- Local dimension inputs. -/
class Clearance (G : Ground) : Prop where
  /-- Isolated means quasi-finite in a neighborhood (dimension formulation). -/
  qf {X Y : Space G.k} (hx : Charted X) (hy : Charted Y)
      {f : X ⟶ Y} {x : pt G.k ⟶ X} (hf : IsolatedAt f x) :
    ∃ s, IsOpen s ∧ bpt x ∈ s ∧
      ∀ {Z W : Space G.k} (_ : Charted Z)
        {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z},
        IsPullback a b f g →
        ∀ w : W.Pt, ptMap a w ∈ s → dimCl w ≤ dimCl (ptMap b w)
  /-- In a meadow fiber we can generize in the free direction. -/
  free {X Y : Space G.k} (hx : Charted X)
      {ι : Type} [Fintype ι] {f : Y ⟶ G.meadow ι} (hf : OpenImm f)
      (v : (prod X Y).Pt) :
    ∃ g, g ⤳ v ∧ ptMap prod.fst g = ptMap prod.fst v ∧
      dimCl (ptMap prod.fst v) + Fintype.card ι ≤ dimCl g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
