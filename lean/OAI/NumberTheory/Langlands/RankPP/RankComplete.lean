module

public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RankedLimit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP

variable {C : Ac} (S : RankPP C) [S.Complete] {X : C}

instance : RankCC (S.pred X) := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (S.pred X) := Ranked.completeLattice _

instance : CutOK (S.pred X) where
  rk_bot := S.len.bot

end OAI.NumberTheory.Langlands.RankPP
