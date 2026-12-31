module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCredit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCreditProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlatClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure

/-! # Closure of LyricCredit -/


public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

theorem lyricCredit (R : Roster) : LyricCredit R := by
  have := lyricFlat R
  have := AG.ultraChartedTheorem R.k
  exact lyricCreditProof R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
