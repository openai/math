module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor.AnchorProof
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-!
# Deep static reduction (closure)
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

public theorem anchor : Anchor :=
  @Anchor.from_comparison EN.readingComparisonResults

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
