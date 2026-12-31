module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Proof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Handy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.CombiClosure
import OAI.NumberTheory.Langlands.EN.Predict.PredictProof

/-! # Closure of the literal estimates -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Logic.Langlands.Pulse

public theorem literalAPI : LiteralAPI := by
  refine @proved Tile.exposureAPI EN.Predict.prediction EN.Predict.information_bound ?_
    Tile.frameAPI Tile.rawAPI
  exact {
    add hw hb _ _ hx hy := hx.add hy hw hb
    mul hw hb _ n hx := hx.scale hw hb (by pulse; positivity) (limited_std n).moderate
    run q hx := hx.run q
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
