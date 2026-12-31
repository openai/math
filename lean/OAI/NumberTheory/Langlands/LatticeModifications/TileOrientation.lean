module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TileBasic
public import OAI.NumberTheory.Langlands.AG.Strong
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-!
# Mosaic orientation
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} [BM (Space k)] [Biv (Space k)]

variable (n E) in
/-- Orientation of tiles (ultimately from ordinary flags). -/
class TileOrientation where
  orient {w : List (Step n E)} (a : Mosaic w) : Op (a.tileBase p k)

variable [TileOrientation p k n E]

def Mosaic.tileOrient (a : Mosaic w) : Op (a.tileBase p k) :=
  TileOrientation.orient a

variable (n E) in
class TileOrientationLaws : Prop where
  strong {w : List (Step n E)} (a : Mosaic w) :
      (a.tileOrient p k).Strong (-a.dim : ℤ)
  proper {w : List (Step n E)} (a : Mosaic w) : BProper (a.tileChain p k)
  properBase {w : List (Step n E)} (a : Mosaic w) : BProper (a.tileBase p k)

variable [TileOrientationLaws p k n E] (a : Mosaic w)

lemma Mosaic.tileOrient_strong : (a.tileOrient p k).Strong (-a.dim : ℤ) :=
  TileOrientationLaws.strong a

lemma Mosaic.tileChain_proper : BProper (a.tileChain p k) :=
  TileOrientationLaws.proper a

lemma Mosaic.tileBase_proper : BProper (a.tileBase p k) :=
  TileOrientationLaws.properBase a

end OAI.NumberTheory.Langlands.LatticeModifications
