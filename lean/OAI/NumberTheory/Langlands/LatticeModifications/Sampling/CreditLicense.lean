module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Lyrics
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody

/-! # Credit license -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall

def creditLicense (R : Roster) : License R where
  Certifies {_ _ _ _ _ _ _ _ ct} crest P vertical :=
    crest.Correct P ∧ ∀ α V, vertical α V → P.Contributes ct α V

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
