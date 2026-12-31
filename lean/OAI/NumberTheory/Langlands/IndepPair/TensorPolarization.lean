module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.RankedMoments

public section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

theorem pair_tensor (P : IndepPair L M N)
    {F F' : Score L} {G G' : Score M}
    (hf : F.L2) (hg : G.L2) (hf' : F'.L2) (hg' : G'.L2) :
    (P.tensor F G).pair (P.tensor F' G') =
      rk (⊤ : M) * F.pair F' + rk (⊤ : L) * G.pair G' + F.mean * G'.mean + F'.mean * G.mean := by
  have hfg : (P.tensor F G).L2 := (hf.mapScore P.leftHom).add' (hg.mapScore P.rightHom)
  have hfg' : (P.tensor F' G').L2 := (hf'.mapScore P.leftHom).add' (hg'.mapScore P.rightHom)
  have h := P.pair_tensor_self (hf.add' hf') (hg.add' hg')
  rw [P.tensor_add, Score.add_pair_self hfg hfg', P.pair_tensor_self hf hg,
    P.pair_tensor_self hf' hg', Score.add_pair_self hf hf', Score.add_pair_self hg hg',
    Score.mean_add hf.l1 hf'.l1, Score.mean_add hg.l1 hg'.l1] at h
  linear_combination h / 2

end OAI.NumberTheory.Langlands.IndepPair
