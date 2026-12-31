module

public import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! Moments of tensor scores. -/

public section

namespace OAI.NumberTheory.Langlands.IndepPair
open MeasureTheory

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)

theorem mean_tensor {F : Score L} {G : Score M} (hF : F.L1) (hG : G.L1) :
    (P.tensor F G).mean = rk (⊤ : M) * F.mean + rk (⊤ : L) * G.mean := by
  rw [tensor, Score.mean_add (hF.mapScore _) (hG.mapScore _),
    RankHom.mean_mapScore, RankHom.mean_mapScore]
  rfl

theorem pair_left_right (F : Score L) (G : Score M) :
    (P.leftHom.mapScore F).pair (P.rightHom.mapScore G) = F.mean * G.mean := by
  have hj := P.joint_tensorGrid F.grid G.grid
  rw [((F.realizes.mapGrid _).fst hj).pair ((G.realizes.mapGrid _).snd hj),
    law_tensorGrid, Score.law_grid, Score.law_grid]
  exact integral_prod_mul id id

theorem pair_tensor_self {F : Score L} {G : Score M} (hF : F.L2) (hG : G.L2) :
    (P.tensor F G).pair (P.tensor F G) =
      rk (⊤ : M) * F.pair F + rk (⊤ : L) * G.pair G + 2 * (F.mean * G.mean) := by
  rw [tensor, Score.add_pair_self (hF.mapScore _) (hG.mapScore _), pair_left_right,
    RankHom.pair_mapScore, RankHom.pair_mapScore]
  rfl

end OAI.NumberTheory.Langlands.IndepPair

