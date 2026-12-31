module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

/-!
Diagonal family cutting canopy at every badge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

section
variable {k : Type} [CommRing k] {X : Space k}

def insertLeft (x : X (baseAlg k)) (Y : Space k) : Y ⟶ X ×ₛ Y :=
  prod.lift (toPt _ ≫ (ptIso k).hom ≫ ofPoint x) (𝟙 Y)

lemma insertLeft_app (x : X (baseAlg k)) (Y : Space k)
    {A : CommAlgCat k} (y : Y A) :
    (insertLeft x Y).app y = (X.map (fromBase A) x, y) := rfl

end

abbrev Strip (S : Shape R) (l : ℕ) := S.atlas l ×ₛ S.atlas l

structure Border {l : ℕ} (Z : Set (Strip S l).Pt) : Prop where
  closed : IsClosed Z
  stable (x y : S.atlas l R.home) (a : S.Actor l R.home) (ha : a.Fits 0) :
    Axle.spot (X := Strip S l) (x,y) ∈ Z → Axle.spot (X := Strip S l) (x,ha.act y) ∈ Z
  fiber (b : Badge S R.home) : ptMap (insertLeft (b.low l) _) ⁻¹' Z = b.shade l

def Borders (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, ∃ Z : Set (Strip S l).Pt, Border Z

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
