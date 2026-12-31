module

public import OAI.NumberTheory.Langlands.BTSmoothing
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.Poles
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Ray smoothing preserves split books

Smoothed slopes have the expected norm. Pairings respect asymptotic
lower bounds from pairings in the BT space (propagating by contraction).
Since through-origin distances are preserved exactly, opposite rays still
give opposite slopes. Thus the `SplitBook` laws hold.

Assumes `SmoothingAPI` (P7 `lem:smooth`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.Filter
open scoped Topology

universe u
variable {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]

namespace SmoothingAPI

variable (H : SmoothingAPI.{u})
variable {o : X} {r r' : ℝ → X}

include H

lemma smth_cone (w : PosReal) (hr : IsBTRay o r) {t : ℝ} (ht : 0 ≤ t) :
    smth o w (r t) = coneAdd (smth o w o) (dilate t (rayFlag o w r)) := by
  rw [Score2.coneAdd_eq, Score2.dilate_eq]
  exact H.smth_ray w hr ht

lemma tendsto_rayFlag (w : PosReal) (hr : IsBTRay o r) :
    Tendsto (fun t => dilate t⁻¹ (smth o w (r t))) atTop (𝓝 (rayFlag o w r)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := tendsto_inv_atTop_zero.mul_const (dist (smth o w o) 0)
  rw [zero_mul] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  dsimp
  rw [H.smth_cone w hr ht.le, dilate_coneAdd _ _ (inv_nonneg.mpr ht.le),
    dilate_dilate _ (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', one_dilate,
    dist_coneAdd_right, dist_dilate_zero _ (inv_nonneg.mpr ht.le)]

lemma rayFlag_norm (w : PosReal) (hr : IsBTRay o r) :
    dist (rayFlag o w r) 0 = d₂ (r 1) o := by
  have h := H.through_origin o w (r 1) o (by simp)
  rw [H.smth_cone w hr zero_le_one, one_dilate, dist_coneAdd_left] at h
  exact h

lemma through_rayFlag (w : PosReal) (hr : IsBTRay o r) (hr' : IsBTRay o r')
    (h : d₂ (r 1) (r' 1) = d₂ (r 1) o + d₂ o (r' 1)) :
    dist (rayFlag o w r) (rayFlag o w r') = d₂ (r 1) (r' 1) := by
  apply le_antisymm
  · rw [h, d₂_comm o, ← H.rayFlag_norm w hr, ← H.rayFlag_norm w hr', dist_comm (rayFlag _ _ r') 0]
    exact dist_triangle _ _ _
  · rw [← H.through_origin o w _ _ h, H.smth_cone w hr zero_le_one,
      H.smth_cone w hr' zero_le_one, one_dilate, one_dilate]
    exact (dist_coneAdd_le ..).trans (by simp)

variable [MetricSpace X] [BTMetric X] [Zero X]

lemma le_pairing_rayFlag (w : PosReal) (hr : IsBTRay 0 r) (hr' : IsBTRay 0 r')
    {a : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t ^ 2 * a ≤ pairing (r t) (r' t)) :
    a ≤ pairing (rayFlag 0 w r) (rayFlag 0 w r') := by
  rw [pairing, H.rayFlag_norm w hr, H.rayFlag_norm w hr']
  -- compare the distances after smoothing
  have d := ((H.tendsto_rayFlag w hr).dist (H.tendsto_rayFlag w hr')).pow 2
  refine ge_of_tendsto ((d.const_sub _).div_const 2) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [dist_dilate _ _ (inv_nonneg.mpr ht.le)]
  have h₁ := h t ht.le
  have speed {r : ℝ → X} (hr : IsBTRay 0 r) :
      dist (r t) 0 = t * d₂ (r 1) 0 := by
    rw [dist_eq_d₂, d₂_comm (r 1)]
    simpa only [hr.start, sub_zero, abs_of_pos ht] using hr.dist ht.le (le_refl 0)
  rw [pairing, speed hr, speed hr', dist_eq_d₂] at h₁
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [← mul_div_assoc, mul_sub, ← mul_pow _ (t⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  linarith only [h₁, pow_le_pow_left₀ dist_nonneg (H.contraction 0 w (r t) (r' t)) 2]

end SmoothingAPI

section PoleFacts

variable {R Y : Type*} [NonUnitalRing R] [MetricSpace Y] [Zero Y]

lemma SplitData.Valid.dual_dist {d : SplitData R Y} (hd : d.Valid)
    {f g} (h : f * g * f = f) (k : g * f * g = g) :
    dist (d.pt .pos f) (d.pt .neg g) = dist (d.pt .pos f) 0 + dist 0 (d.pt .neg g) := by
  refine le_antisymm (dist_triangle ..) ?_
  rw [dist_comm 0]
  refine le_of_sq_le_sq ?_ dist_nonneg
  have q := hd.dual_pair h k
  rw [← hd.norm .pos ⟨_, h⟩, ← hd.norm .neg ⟨_, k⟩, pairing] at q
  linarith only [q, sq_nonneg (dist (d.pt .pos f) 0 - dist (d.pt .neg g) 0)]

lemma SplitRay.Valid.norm {P : SplitRay R Y} (h : P.Valid) (a) {f} (hf : VReg f)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (P.pt a f t) 0 ^ 2 = t ^ 2 * P.weight f :=
  (h.slice ht).norm a hf

lemma SplitRay.Valid.norm_one {P : SplitRay R Y} (h : P.Valid) (a) {f} (hf : VReg f) :
    dist (P.pt a f 1) 0 ^ 2 = P.weight f := by
  simpa using h.norm a hf zero_le_one

lemma SplitRay.Valid.start {P : SplitRay R Y} (h : P.Valid) (a) {f} (hf : VReg f) :
    P.pt a f 0 = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  simpa using h.norm a hf (le_refl 0)

end PoleFacts

namespace SplitRay
variable {R : Type*} [Zero X]

/-- Raw book of smoothed slopes. -/
def smooth (P : SplitRay R X) (w : PosReal) :
    SplitData R (Score2 (BTWin (0 : X) w)) where
  pt a f := rayFlag 0 w (P.pt a f)
  rk := P.weight

variable [MetricSpace X] [BTMetric X] [NonUnitalRing R] {P : SplitRay R X}

omit [RankCC X] in
lemma Valid.isBTRay (h : P.Valid) (a) {f} (hf : VReg f) :
    IsBTRay 0 (P.pt a f) where
  start := h.start a hf
  dist ht hu := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, dist_comm 0,
      ← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)]
    rw [h.speed a hf ht hu, mul_pow, sq_abs, h.norm_one a hf]

lemma Valid.smooth (H : SmoothingAPI.{u}) (h : P.Valid) (w : PosReal) :
    (P.smooth w).Valid where
  norm a {f} hf := by
    simp only [SplitRay.smooth]
    rw [H.rayFlag_norm w (h.isBTRay a hf), ← dist_eq_d₂]
    exact h.norm_one a hf
  rk_add hp hq hpq hqp := by
    simp only [SplitRay.smooth]
    simpa [SplitRay.slice] using (h.slice zero_le_one).rk_add hp hq hpq hqp
  dual_pair {f g} hgk k := by
    have hf := h.isBTRay .pos ⟨_, hgk⟩
    have hg := h.isBTRay .neg ⟨_, k⟩
    have d := (h.slice zero_le_one).dual_dist hgk k
    rw [dist_eq_d₂, dist_eq_d₂, dist_eq_d₂] at d
    simp only [SplitRay.smooth]
    rw [pairing, H.rayFlag_norm w hf, H.rayFlag_norm w hg, H.through_rayFlag w hf hg d]
    simpa [SplitRay.slice, pairing, dist_eq_d₂] using (h.slice zero_le_one).dual_pair hgk k
  disj_pair hf hg hd := H.le_pairing_rayFlag w (h.isBTRay _ hf) (h.isBTRay _ hg)
    (fun t ht => by rw [mul_zero]; exact (h.slice ht).disj_pair hf hg hd)
  pos_le_pair hf hg hk h₁ h₂ := H.le_pairing_rayFlag w (h.isBTRay _ hf) (h.isBTRay _ hg)
    (fun _ ht => (h.slice ht).pos_le_pair hf hg hk h₁ h₂)
  neg_le_pair hf hg hk h₁ h₂ := H.le_pairing_rayFlag w (h.isBTRay _ hf) (h.isBTRay _ hg)
    (fun _ ht => (h.slice ht).neg_le_pair hf hg hk h₁ h₂)

end SplitRay

end OAI.NumberTheory.Langlands
