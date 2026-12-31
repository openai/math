module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Tensor of bounded scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
variable [NeutralTensor R] (F G : BS A) (H K : BS B)

lemma mean_tensor : (F ⊗ₛ H).mean = F.mean + H.mean := by
  unfold mean Score.nmean
  rw [tensor_s, Score.tensor, IndepPair.mean_tensor _ F.l1 H.l1,
    A.rk_top, B.rk_top, (A ⊗ᵣ B).rk_top, Reg.rank_tensor]
  field_simp [A.pos.ne', B.pos.ne']

lemma sq_tensor :
    (F ⊗ₛ H).sq = F.sq + H.sq + 2 * (F.mean * H.mean) := by
  unfold sq pair mean Score.npair Score.nmean
  rw [tensor_s, Score.tensor, IndepPair.pair_tensor_self _ F.l2 H.l2,
    A.rk_top, B.rk_top, (A ⊗ᵣ B).rk_top, Reg.rank_tensor]
  field_simp [A.pos.ne', B.pos.ne']

lemma pair_tensor :
    (F ⊗ₛ H).pair (G ⊗ₛ K) = F.pair G + H.pair K + F.mean * K.mean + G.mean * H.mean := by
  have z := sq_add (F ⊗ₛ H) (G ⊗ₛ K)
  rw [← add_tensor, sq_tensor, sq_add, sq_add, mean_add, mean_add, sq_tensor, sq_tensor] at z
  linarith

lemma d_sq_tensor :
    (F ⊗ₛ H).d (G ⊗ₛ K) ^ 2 = F.d G ^ 2 + H.d K ^ 2 +
      2 * ((F.mean - G.mean) * (H.mean - K.mean)) := by
  rw [d_sq, sq_tensor, sq_tensor, pair_tensor, d_sq, d_sq]
  ring

lemma d_tensL : (F ⊗ₛ H).d (G ⊗ₛ H) = F.d G := by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  simp [d_sq_tensor]

lemma d_tensR : (F ⊗ₛ H).d (F ⊗ₛ K) = H.d K := by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  simp [d_sq_tensor]

lemma d_tensor_le : (F ⊗ₛ H).d (G ⊗ₛ K) ≤ F.d G + H.d K := by
  refine (triangle _ (G ⊗ₛ H) _).trans_eq ?_
  rw [d_tensL, d_tensR]

lemma d₁_zero_tensor (C : Reg R) :
    ((0 : BS C) ⊗ₛ F).d₁ ((0 : BS C) ⊗ₛ G) = F.d₁ G := by
  rw [d₁, d₁, zero_tensor_s, zero_tensor_s]
  exact RankHom.nd1_mapScore _ C.rk_pos _ _

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
