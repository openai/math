module

public import OAI.NumberTheory.Langlands.Normalized
public import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Positive scales preserve normalized units

In particular change of coordinates and nonempty tilings obey identical
pair-law and distance rules, even for a rank-zero array. A few variants
with zero flag facilitate rewriting moments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankHom

open MeasureTheory

variable {L M : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  (f : RankHom L M)

theorem rk_top_scale : rk (⊤ : M) = f.scale * rk (⊤ : L) := by
  rw [← map_top f.toBoundedLatticeHom]
  exact f.rk_apply ⊤

variable (h : 0 < f.scale)

include h

@[simp] theorem nrk_apply (x : L) : nrk (f x) = nrk x := by
  rw [nrk, nrk, rk_apply, f.rk_top_scale, mul_div_mul_left _ _ h.ne']

@[simp] theorem nrdist_apply (x y : L) : nrdist (f x) (f y) = nrdist x y := by
  rw [nrdist, nrdist, rdist_apply, f.rk_top_scale, mul_div_mul_left _ _ h.ne']

variable [CutOK L]

theorem normalized_scale :
    ENNReal.ofReal (rk (⊤ : M))⁻¹ * ENNReal.ofReal f.scale =
      ENNReal.ofReal (rk (⊤ : L))⁻¹ := by
  rw [f.rk_top_scale, mul_inv_rev, ← ENNReal.ofReal_mul, mul_assoc, inv_mul_cancel₀ h.ne',
    mul_one]
  exact mul_nonneg (inv_nonneg.mpr (rk_nonneg _)) (inv_nonneg.mpr h.le)

variable [CutOK M] (F G : Score L)

@[simp] theorem nlaw_mapScore : (f.mapScore F).nlaw = F.nlaw := by
  rw [Score.nlaw, Score.nlaw, law_mapScore, smul_smul, f.normalized_scale h]

@[simp] theorem npairLaw_mapScore :
    (f.mapScore F).npairLaw (f.mapScore G) = F.npairLaw G := by
  rw [Score.npairLaw, Score.npairLaw, pairLaw_mapScore, smul_smul, f.normalized_scale h]

@[simp] theorem nmean_mapScore : (f.mapScore F).nmean = F.nmean := by
  rw [Score.nmean, Score.nmean, mean_mapScore, f.rk_top_scale, mul_div_mul_left _ _ h.ne']

@[simp] theorem npair_mapScore : (f.mapScore F).npair (f.mapScore G) = F.npair G := by
  rw [Score.npair, Score.npair, pair_mapScore, f.rk_top_scale, mul_div_mul_left _ _ h.ne']

@[simp] theorem nd1_mapScore : (f.mapScore F).nd1 (f.mapScore G) = F.nd1 G := by
  rw [Score.nd1, Score.nd1, d1_mapScore, f.rk_top_scale, mul_div_mul_left _ _ h.ne']

@[simp] theorem nd2_mapScore : (f.mapScore F).nd2 (f.mapScore G) = F.nd2 G := by
  rw [Score.nd2, Score.nd2, d2_mapScore, f.rk_top_scale, Real.sqrt_mul h.le,
    mul_div_mul_left _ _ (Real.sqrt_pos_of_pos h).ne']

@[simp] theorem nd1_mapScore_zero : (f.mapScore F).nd1 0 = F.nd1 0 := by
  rw [← f.mapScore_zero, nd1_mapScore _ h]

@[simp] theorem nd2_mapScore_zero : (f.mapScore F).nd2 0 = F.nd2 0 := by
  rw [← f.mapScore_zero, nd2_mapScore _ h]

end OAI.NumberTheory.Langlands.RankHom
