module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.Score.NormalizedBounds
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Normalized metrics on bounded scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

omit [Coherent R] in
lemma Reg.rk_top (A : Reg R) : rk (⊤ : A.Cut) = A.b.rank := by simp; rfl

omit [Coherent R] in
lemma Reg.rk_pos (A : Reg R) : 0 < rk (⊤ : A.Cut) := A.pos.trans_eq A.rk_top.symm

namespace BS
variable (F G H : BS A)

lemma l2 : F.s.L2 := F.bd.l2
lemma l1 : F.s.L1 := F.l2.l1

lemma d₁_nonneg : 0 ≤ F.d₁ G := F.s.nd1_nonneg _
lemma d_nonneg : 0 ≤ F.d G := F.s.nd2_nonneg _
lemma d₁_comm : F.d₁ G = G.d₁ F := F.s.nd1_comm _
lemma d_comm : F.d G = G.d F := F.s.nd2_comm _
@[simp] lemma d₁_self : F.d₁ F = 0 := F.s.nd1_self
@[simp] lemma d_self : F.d F = 0 := F.s.nd2_self

lemma d₁_le : F.d₁ G ≤ F.d G := Score.nd1_le_nd2 F.l2 G.l2
lemma d₁_triangle : F.d₁ H ≤ F.d₁ G + G.d₁ H := Score.nd1_triangle F.l1 G.l1 H.l1
lemma triangle : F.d H ≤ F.d G + G.d H := Score.nd2_triangle F.l2 G.l2 H.l2

lemma d₁_add : (F + H).d₁ (G + H) ≤ F.d₁ G :=
  div_le_div_of_nonneg_right (Score.d1_contract_add F.l1 G.l1 H.l1) A.rk_pos.le

lemma d_sq : F.d G ^ 2 = F.sq + G.sq - 2 * F.pair G := Score.nd2_sq F.l2 G.l2
lemma d_zero_sq : F.d 0 ^ 2 = F.sq := F.s.nd2_zero_sq
lemma sq_nn : 0 ≤ F.sq := (sq_nonneg _).trans_eq F.d_zero_sq

lemma d_mix_sq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (F.mix G t).d H ^ 2 ≤ (1-t) * F.d H ^ 2 + t * G.d H ^ 2 -
      (1-t) * t * F.d G ^ 2 :=
  Score.nd2_sq_combo_le F.l2 G.l2 H.l2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

lemma d_mid_sq :
    (F.mid G).d H ^ 2 ≤ (F.d H ^ 2 + G.d H ^ 2)/2 - F.d G ^ 2 / 4 := by
  refine (F.d_mix_sq G H (t := 1/2) (by constructor <;> norm_num)).trans_eq ?_
  ring

lemma pair_comm : F.pair G = G.pair F := F.s.npair_comm _
@[simp] lemma mean_zero : (0 : BS A).mean = 0 := by simp [mean, Score.nmean]
@[simp] lemma pair_zero : F.pair 0 = 0 := by simp [pair, Score.npair]
@[simp] lemma zero_pair : (0 : BS A).pair F = 0 := by rw [pair_comm, pair_zero]
@[simp] lemma sq_zero : (0 : BS A).sq = 0 := pair_zero _

lemma mean_add : (F+G).mean = F.mean + G.mean := by
  unfold mean Score.nmean
  rw [add_s, Score.mean_add F.l1 G.l1, add_div]

lemma sq_add : (F+G).sq = F.sq + G.sq + 2 * F.pair G := by
  unfold sq pair Score.npair
  rw [add_s, Score.add_pair_self F.l2 G.l2]
  ring

lemma add_pair : F.pair H + G.pair H ≤ (F + G).pair H := by
  unfold pair Score.npair
  rw [← add_div, add_s]
  exact div_le_div_of_nonneg_right (Score.pair_add_le F.l2 G.l2 H.l2) A.rk_pos.le

section
variable {r : ℝ} (hr : 0 ≤ r)
include hr

lemma mean_scale : (F.scale r).mean = r * F.mean := by
  unfold mean Score.nmean
  rw [scale_s, Score.mean_scale _ hr, mul_div_assoc]

lemma pair_scale : F.pair (G.scale r) = r * F.pair G := F.s.npair_scale _ hr
lemma scale_pair : (F.scale r).pair G = r * F.pair G := F.s.scale_npair _ hr

lemma sq_scale : (F.scale r).sq = r^2 * F.sq := by
  rw [sq, sq, scale_pair _ _ hr, pair_scale _ _ hr, ← mul_assoc, pow_two]

lemma d_scale : (F.scale r).d (G.scale r) = r * F.d G := by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg hr (d_nonneg ..))).mp
  rw [d_sq, sq_scale _ hr, sq_scale _ hr, scale_pair _ _ hr,
    pair_scale _ _ hr, mul_pow, d_sq]
  ring

end

lemma mean_mix {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (F.mix G t).mean = (1-t)*F.mean + t*G.mean := by
  rw [mix, mean_add, mean_scale _ (sub_nonneg.mpr ht.2), mean_scale _ ht.1]

lemma mean_mid :
    (F.mid G).mean = (F.mean + G.mean)/2 := by
  rw [mid_eq, mean_scale _ (by norm_num), mean_add]; ring

variable (e : Link A B)

@[simp] lemma mean_mv : (F.mv e).mean = F.mean := by
  rw [mean, mean, mv_s, IsoA.score]
  exact e.iso.rankHom.nmean_mapScore (show (0:ℝ) < 1 by norm_num) _

lemma pair_mv : (F.mv e).pair (G.mv e) = F.pair G := by
  rw [pair, pair, mv_s, mv_s, IsoA.score, IsoA.score]
  exact e.iso.rankHom.npair_mapScore (show (0:ℝ) < 1 by norm_num) _ _

@[simp] lemma sq_mv : (F.mv e).sq = F.sq := pair_mv ..

lemma d₁_mv : (F.mv e).d₁ (G.mv e) = F.d₁ G := by
  rw [d₁, d₁, mv_s, mv_s, IsoA.score, IsoA.score]
  exact e.iso.rankHom.nd1_mapScore (show (0:ℝ) < 1 by norm_num) _ _

lemma d_mv : (F.mv e).d (G.mv e) = F.d G := by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  rw [d_sq, d_sq, sq_mv, sq_mv, pair_mv]

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
