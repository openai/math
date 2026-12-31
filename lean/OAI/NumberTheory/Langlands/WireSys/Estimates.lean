module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.RankPP.Transport
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Rank, distance and order estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y Z : C}

theorem mass_iso (e : IsoA X Y) : S.mass X = S.mass Y := by
  simpa only [PP.map_hom_top, rk_top] using (S.rk_map_hom e ⊤).symm

theorem gap_cyl (Y : C) (p q : S.pred X) :
    gap (S.ten.cyl Y p) (S.ten.cyl Y q) = gap p q * S.mass Y := by
  simpa only [rankCyl_scale, rankCyl_apply, mul_comm (S.mass Y)] using
    (S.rankCyl Y).gap_apply p q

theorem dist_cyl (Y : C) (p q : S.pred X) :
    dist (S.ten.cyl Y p) (S.ten.cyl Y q) = dist p q * S.mass Y := by
  simpa only [rankCyl_scale, rankCyl_apply, mul_comm (S.mass Y), dist_eq_rdist] using
    (S.rankCyl Y).rdist_apply p q

theorem cyl_le_cyl_iff (h : 0 < S.mass Y) (p q : S.pred X) :
    S.ten.cyl Y p ≤ S.ten.cyl Y q ↔ p ≤ q :=
  (S.rankCyl Y).le_iff_le (by rwa [rankCyl_scale]) _ _

theorem rk_lcyl (Y : C) (p : S.pred X) :
    rk (S.ten.lcyl Y p) = S.mass Y * rk p := by
  simpa only [rankLCyl_scale, rankLCyl_apply] using
    (S.rankLCyl Y).rk_apply p

theorem gap_lcyl (Y : C) (p q : S.pred X) :
    gap (S.ten.lcyl Y p) (S.ten.lcyl Y q) = S.mass Y * gap p q := by
  simpa only [rankLCyl_scale, rankLCyl_apply] using
    (S.rankLCyl Y).gap_apply p q

theorem dist_lcyl (Y : C) (p q : S.pred X) :
    dist (S.ten.lcyl Y p) (S.ten.lcyl Y q) = S.mass Y * dist p q := by
  simpa only [rankLCyl_scale, rankLCyl_apply, dist_eq_rdist] using
    (S.rankLCyl Y).rdist_apply p q

theorem lcyl_le_lcyl_iff (h : 0 < S.mass Y) (p q : S.pred X) :
    S.ten.lcyl Y p ≤ S.ten.lcyl Y q ↔ p ≤ q :=
  (S.rankLCyl Y).le_iff_le (by rwa [rankLCyl_scale]) _ _

theorem rk_cyl12 (Y : C) (p : S.pred (X ⊗ₒ Z)) :
    rk (S.ten.cyl12 Y p) = rk p * S.mass Y := by
  simpa only [rankCyl12_scale, rankCyl12_apply, mul_comm (S.mass Y)] using
    (S.rankCyl12 Y).rk_apply p

theorem gap_cyl12 (Y : C) (p q : S.pred (X ⊗ₒ Z)) :
    gap (S.ten.cyl12 Y p) (S.ten.cyl12 Y q) = gap p q * S.mass Y := by
  simpa only [rankCyl12_scale, rankCyl12_apply, mul_comm (S.mass Y)] using
    (S.rankCyl12 Y).gap_apply p q

theorem dist_cyl12 (Y : C) (p q : S.pred (X ⊗ₒ Z)) :
    dist (S.ten.cyl12 Y p) (S.ten.cyl12 Y q) = dist p q * S.mass Y := by
  simpa only [rankCyl12_scale, rankCyl12_apply, mul_comm (S.mass Y), dist_eq_rdist] using
    (S.rankCyl12 Y).rdist_apply p q

theorem cyl12_le_cyl12_iff (h : 0 < S.mass Y) (p q : S.pred (X ⊗ₒ Z)) :
    S.ten.cyl12 Y p ≤ S.ten.cyl12 Y q ↔ p ≤ q :=
  (S.rankCyl12 Y).le_iff_le (by rwa [rankCyl12_scale]) _ _

theorem rk_cyl13 (Y : C) (p : S.pred (X ⊗ₒ Z)) :
    rk (S.ten.cyl13 Y p) = rk p * S.mass Y := by
  simpa only [rankCyl13_scale, rankCyl13_apply, mul_comm (S.mass Y)] using
    (S.rankCyl13 Y).rk_apply p

theorem gap_cyl13 (Y : C) (p q : S.pred (X ⊗ₒ Z)) :
    gap (S.ten.cyl13 Y p) (S.ten.cyl13 Y q) = gap p q * S.mass Y := by
  simpa only [rankCyl13_scale, rankCyl13_apply, mul_comm (S.mass Y)] using
    (S.rankCyl13 Y).gap_apply p q

theorem dist_cyl13 (Y : C) (p q : S.pred (X ⊗ₒ Z)) :
    dist (S.ten.cyl13 Y p) (S.ten.cyl13 Y q) = dist p q * S.mass Y := by
  simpa only [rankCyl13_scale, rankCyl13_apply, mul_comm (S.mass Y), dist_eq_rdist] using
    (S.rankCyl13 Y).rdist_apply p q

theorem cyl13_le_cyl13_iff (h : 0 < S.mass Y) (p q : S.pred (X ⊗ₒ Z)) :
    S.ten.cyl13 Y p ≤ S.ten.cyl13 Y q ↔ p ≤ q :=
  (S.rankCyl13 Y).le_iff_le (by rwa [rankCyl13_scale]) _ _

end OAI.NumberTheory.Langlands.WireSys
