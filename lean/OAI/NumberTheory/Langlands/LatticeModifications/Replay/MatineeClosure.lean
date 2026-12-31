module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Balcony
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Curtain
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.WardClosed
import OAI.NumberTheory.Langlands.Recording.FlexClosure
import OAI.NumberTheory.Langlands.DeskWidthProof

/-! Closure of Matinee. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

public theorem matinee : Curtain := by
  exact @Matinee.curtain Recording.hasDeskWidth Serre.available Recording.hasFlexExtension
    polarWard Obstruction.widthBound

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
