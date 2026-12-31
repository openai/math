module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Bound

import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Finish
import OAI.NumberTheory.Langlands.Recording.RevealProof
import OAI.NumberTheory.Langlands.Recording.Spectator.SpectatorProof
import OAI.NumberTheory.Langlands.Recording.ScriptProof

/-!
# Width bound
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

theorem widthBound : WidthBound := by
  let := Recording.Spectator.available
  exact @result Recording.hasReveals Recording.canRead

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
