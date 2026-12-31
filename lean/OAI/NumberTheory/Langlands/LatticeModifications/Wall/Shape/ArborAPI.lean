module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
public import OAI.NumberTheory.Langlands.AG.EQC.Budget
public import OAI.NumberTheory.Langlands.AG.GD.Tile

/-!
# Arbor contract: positivity from the Hasse device

For a fixed shape S the finite-level residual groupoids eventually enjoy:
tiles; full positivity for the width price; weak for any one slot's width;
budget inequalities (also weak) for the vertex and auxiliary prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Filter

variable {R : Roster}

structure Rooted (S : Shape R) (l : ℕ) : Prop where
  tiled : (S.gd l).Tiled
  positive (hl : 1 ≤ (l : ℕ∞)) {w} (hw : S.ValidWidth w) :
    EPicR.pull (S.forgetMap hl) (S.widthPrice w) ∈ (S.gd l).positive
  slot (hl : 1 ≤ (l : ℕ∞)) (i) {w} (hw : S.SlotWidth i w) :
    EPicR.pull (S.forgetMap hl) (S.slotPrice i w) ∈ (S.gd l).weak
  vertexWeak (hl : 1 ≤ (l : ℕ∞)) (i v) :
    EPicR.pull (S.forgetMap hl) (S.vertexClass i v) ∈ (S.gd l).weak
  vertex (hl : 1 ≤ (l : ℕ∞)) (i v e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.vertexCoin i v e).eqc).Budget R.p
      (EPicR.pull (S.forgetMap hl) (S.vertexClass i v))
  aux (hl : 1 ≤ (l : ℕ∞)) (i j e) :
    ((EQC.pull (S.forgetMap hl)).obj (S.pane i (.inr j) e).dst.eqc).Budget R.p
      (EPicR.pull (S.forgetMap hl) (S.auxClass i j))

def ArborLaw : Prop := ∀ {R} (S : Shape R), ∀ᶠ l in atTop, S.Rooted l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
