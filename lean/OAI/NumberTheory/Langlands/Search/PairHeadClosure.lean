module

public import OAI.NumberTheory.Langlands.Search.Postage
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Score degree as pairing with an indicator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search

theorem pairHead : PairHead where
  eq_pair F u := by
    rw [pairing_comm, Score2.pairing_eq]
    exact Score.degree_apply F.l2.l1 u

end OAI.NumberTheory.Langlands.Search
