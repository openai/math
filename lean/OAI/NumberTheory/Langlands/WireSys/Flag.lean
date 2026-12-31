module

public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-! Flags with finite second moment in a wire system. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Complete] {X Y : C}

abbrev Flag (X : C) := Score2 (S.pred X)

def trans (e : IsoA X Y) : S.Flag X → S.Flag Y :=
  (S.rankIso e).mapScore2

def tensor [S.Independent] : S.Flag X → S.Flag Y → S.Flag (X ⊗ₒ Y) :=
  (S.pair X Y).tensor2

end OAI.NumberTheory.Langlands.WireSys
