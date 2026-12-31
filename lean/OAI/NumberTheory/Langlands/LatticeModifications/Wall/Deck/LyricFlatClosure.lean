module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlatProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP

/-! # Closure of LyricFlat -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

theorem lyricFlat (R : Roster) : LyricFlat R := by
  have := AG.ampleAPI
  have := AG.chartedAPI R.k
  have := plumb R
  have := Ground.meadowQPTheorem R.toGround
  exact lyricFlatProof R (fun ι => MeadowQP.pqp ι)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
