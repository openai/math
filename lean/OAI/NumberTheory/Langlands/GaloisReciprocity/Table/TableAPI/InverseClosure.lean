module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.InverseClosure

/-!
# Residue table API closure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- Residue interpolation from chambers via rate amplification, synchronization,
permutations and component quotient. -/
theorem TableAPI.proved : TableAPI := by
  constructor
  intro R _ _ _ t r c p e d h
  obtain ⟨W, _, th, s, hs⟩ := Vinyl.press p e d h
  obtain ⟨f, match_s⟩ := Vinyl.spin th s hs
  exact Vinyl.needle_lift match_s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
