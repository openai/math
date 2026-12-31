module

public import OAI.NumberTheory.Langlands.OrbitsLocalization
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Separation
import OAI.NumberTheory.Langlands.GaugeAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-! Residual vanishing via degree-ratio support. If a torsion object M has zero
residual, then a maximal degree-ratio point positive on M must lie in the
closure of the union of compact tangents.

Indeed, comparing x(Y) via deg(N ⊗ M ⊗ Y), deg(N ⊗ M) along a ratio family,
one may compute both degrees entirely in compact lengths. Therefore x(Y) is
bounded by the supremum at compact tangents, for all Y. Now separate as usual. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {S : Arith} [TotalOnKit S] [SlopeTensor S] [EvalPointKit S]
    {ι : Type} {V : ι → S.Place} (hv : Pairwise (fun i j => (V i).Coprime (V j)))

include hv

private theorem no_more {M} [IsTorsion M] (h : Arith.residual V M = 0)
    (N Y : S.C) (c : ℝ) (hc : ∀ i (e : (V i).Eval), e.point Y ≤ c) :
    S.deg (N ⊗ₒ (M ⊗ₒ Y)) ≤ c * S.deg (N ⊗ₒ M) := by
  have r := isBoundedSize_residual hv
  have hnm := r.tensor_eq_zero h N
  rw [← S.deg_iso (tAssoc ..), S.deg_iso (tBraid ..),
    sub_eq_zero.mp (r.tensor_eq_zero hnm Y), sub_eq_zero.mp hnm, ← tsum_mul_left]
  refine (summable_total hv _).tsum_le_tsum (fun i => ?_) ((summable_total hv _).mul_left c)
  rw [← Place.totalOn_univ, ← Place.totalOn_univ]
  exact (V i).totalOn_tensor_le _ (.of_forall fun e => by rw [← e.point_apply]; exact hc i e)

variable {R : Arith} (m : Map R S)
    {M} [IsTorsion M] (h : Arith.residual V (m.c M) = 0)
    (x : Point R) (hr : x.coord ∈ Point.ratioSet R.deg) (hx : 0 < x M)

include h hr hx

theorem tangent_upper (Y : R.C) (c : ℝ)
    (hc : ∀ i (e : (V i).Eval), e.point.restrict m Y ≤ c) :
    x Y ≤ c := by
  apply le_of_mul_le_mul_left _ hx
  rw [← x.tensor, mul_comm _ c]
  have : Point.ratioSet R.deg ⊆ {a | a (M ⊗ₒ Y) ≤ c * a M} := by
    apply Point.ratioSet_subset
      (isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _)))
    intro N _ hn
    rw [Set.mem_ofPred_eq, Pi.mul_apply, Point.ratio, Point.ratio, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn.le
    have := m.tor_c M
    rw [← m.deg_eq, ← m.deg_eq (N ⊗ₒ M), ← S.deg_iso (m.tc.mul ..),
      ← S.deg_iso (m.tc.mul ..)]
    refine (S.deg_iso ((tLeft (m.c N)).iso (m.tc.mul M Y))).symm.trans_le ?_
    exact no_more hv h _ _ _ hc
  exact this hr

theorem tangent_closure (maximal : ∀ y, x ≤ y → x = y) {K : Set (Point R)} (hk : IsCompact K)
    (hs : ∀ i (e : (V i).Eval), e.point.restrict m ∈ K) : x ∈ K := by
  by_contra hn
  obtain ⟨t,hk',ht⟩ := PointTest.exists_resp hk (isCompact_singleton (x := x))
    (by rintro _ rfl y hy le; exact hn ((maximal y le).symm ▸ hy)) (1/3) (by norm_num)
  have bad := tangent_upper hv m h x hr hx t.f.range.quot (1/3 * R.rk t.tgt.obj)
    (fun i e => by
      rw [t.quot]
      exact mul_le_mul_of_nonneg_right (by linarith [hk' _ (hs i e)]) t.pos.le)
  rw [t.quot, mul_le_mul_iff_left₀ t.pos] at bad
  linarith [ht x rfl]

end OAI.NumberTheory.Langlands.FundamentalCurve
