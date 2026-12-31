module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricTune

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricTuneProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Auditorium
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure

/-! # Closure of LyricTune -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

theorem lyricTune (R : Roster) : LyricTune R := by
  have := AG.ampleAPI
  have := AG.chartedAPI R.k
  have := plumb R
  have := Ground.meadowQPTheorem R.toGround
  have := auditoriumAPI R
  have := AG.affineSpreadLaw
  have := AG.chartCovers R.k
  exact lyricTuneProof R (fun ι => MeadowQP.pqp ι)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
