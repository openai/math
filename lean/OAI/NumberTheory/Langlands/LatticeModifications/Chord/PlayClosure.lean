module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayProof
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-!
# PlayLaw closure seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

theorem playLaw : PlayLaw := by
  have : SealLaw := sealLaw
  exact play_of_seal

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
