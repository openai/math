module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clearance

/-!
# Additional dimension inputs on charts with meadow coordinates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

/-- Ambient room, cutting and generalizing properties. -/
class Pruning (G : Ground) : Prop extends Clearance G where
  /-- Upper bound for a product with a meadow open. -/
  upper {X Y : Space G.k} (hx : Charted X)
      {ι : Type} [Finite ι] {f : Y ⟶ G.meadow ι} (hf : OpenImm f)
      (v : (prod X Y).Pt) :
    dimCl v ≤ dimCl (ptMap prod.fst v) + Nat.card ι
  /-- Dimension lower bound cutting by coordinates through a point. -/
  cut {X : Space G.k} (hx : Charted X) {ι : Type} [Finite ι]
      {f : X ⟶ G.meadow ι} {a : pt G.k ⟶ G.meadow ι} {x z : X.Pt}
      (h : x ⤳ z) (e : ptMap f z = bpt a) :
    ∃ y, x ⤳ y ∧ y ⤳ z ∧ ptMap f y = bpt a ∧ dimCl x ≤ dimCl y + Nat.card ι
  /-- Isolated between equal-dimensional meadow opens: universally lifting
  generalizations over a neighborhood of the point. -/
  lift {X Y : Space G.k} {ι κ : Type} [Finite ι] [Finite κ]
      {i : X ⟶ G.meadow ι} {j : Y ⟶ G.meadow κ} (hi : OpenImm i) (hj : OpenImm j)
      (hd : Nat.card ι = Nat.card κ)
      {f : X ⟶ Y} {x : pt G.k ⟶ X} (hf : IsolatedAt f x) :
    ∃ s, IsOpen s ∧ bpt x ∈ s ∧
      ∀ {Z W : Space G.k} (_ : Charted Z)
        {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z},
        IsPullback a b f g →
        ∀ w : W.Pt, ptMap a w ∈ s → ∀ z, z ⤳ ptMap b w →
          ∃ w', w' ⤳ w ∧ ptMap b w' = z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
