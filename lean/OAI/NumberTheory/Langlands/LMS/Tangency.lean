module

public import OAI.NumberTheory.Langlands.LMS.Slope
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Tangency under grading in cone systems

By a lattice cut, `z` and its grading have the same meet and join against `k`
(for separated split `k`). Hence same norm, and same midpoint with `k`, hence
asymptotic tangency against the scalar probe.
-/

public section
namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open _root_.Filter Topology
variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C} (h : A.Same B)
  {a x : S A} {b y : S B} {z : S h.sum}

theorem meet_join_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) :
    z ⊓ S.sum h a b = S.gr h z ⊓ S.sum h a b ∧
    z ⊔ S.sum h a b = S.gr h z ⊔ S.sum h a b := by
  have g₁ := S.gr_mono h h₁
  have g₂ := S.gr_mono h h₂
  rw [S.gr_sum] at g₁ g₂
  rw [S.inf_sum_cut _ h₁ h₂, S.inf_sum_cut _ g₁ g₂, S.sup_sum_cut _ h₁ h₂,
    S.sup_sum_cut _ g₁ g₂]
  simp [gr]

theorem midpoint_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) (r : ℝ) :
    interp z (shift (S.sum h a b) r) (1/2) =
      interp (S.gr h z) (shift (S.sum h a b) r) (1/2) := by
  have := BTMetric.rankCC (S h.sum)
  have m (u : S h.sum) := BT.interp_shift_shift u (S.sum h a b) (t := 1/2)
    (by norm_num) (by norm_num) 0 r
  simp only [shift_zero] at m
  obtain ⟨g₁, g₂⟩ := S.meet_join_cut h h₁ h₂
  rw [m, m, ← interp_sup_inf z, g₁, g₂, interp_sup_inf]

theorem midpoint_probe {r t : ℝ}
    (h₁ : shift 0 (-r) ≤ z) (h₂ : z ≤ shift 0 r) (ht : 2 * r ≤ t) :
    interp z (S.probe h t) (1/2) = interp (S.gr h z) (S.probe h t) (1/2) := by
  rw [← S.sum_zero_zero h, ← sum_shift] at h₁ h₂
  have he : S.probe h t = shift (S.sum h (shift 0 (r-t)) (shift 0 r)) (-r) := by
    rw [probe, ← sum_shift, shift_shift, shift_shift, add_neg_cancel, shift_zero,
      show r-t+-r = -t by ring]
  rw [he]
  exact S.midpoint_cut h
    ((S.sum_mono h (shift_mono le_rfl (by linarith)) le_rfl).trans h₁) h₂ _

variable [S.Cone]

theorem dist_gr_zero (z : S h.sum) : dist (S.gr h z) 0 = dist z 0 := by
  obtain ⟨a, y, h₁⟩ := S.exists_sum_le h z
  obtain ⟨x, b, h₂⟩ := S.exists_sum_ge h z
  obtain ⟨g₁, g₂⟩ := S.meet_join_cut h h₁ h₂
  have he := dist_sup_zero_sq_add_dist_inf_zero_sq z (S.sum h a b)
  rw [g₁, g₂, dist_sup_zero_sq_add_dist_inf_zero_sq, add_left_inj] at he
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

theorem dilate_probe_one {t : ℝ} (ht : 0 ≤ t) :
    dilate t (S.probe h 1) = S.probe h t := by
  rw [probe, ← sum_dilate, dilate_shift _ ht, dilate_zero, dilate_zero, mul_neg_one]
  rfl

theorem pairing_probe_one (z : S h.sum) :
    pairing z (S.probe h 1) = -(A.dim / h.sum.dim * rk (S.proj h z)) := by
  apply tendsto_nhds_unique _ (S.tendsto_probe_slope h z).neg
  have hz : Tendsto (fun t : ℝ => dist z 0 ^ 2 / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  rw [← sub_zero (pairing ..)]
  apply (tendsto_const_nhds.sub hz).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp := pairing_dilate_right z (S.probe h 1) ht.le
  rw [pairing, dist_dilate_zero _ ht.le, mul_pow, probe_norm, dilate_probe_one _ _ ht.le] at hp
  rw [← (div_eq_iff ht.ne').mpr (hp.trans (mul_comm ..))]
  ring

theorem pairing_probe_gr (z : S h.sum) :
    pairing z (S.probe h 1) = pairing (S.gr h z) (S.probe h 1) := by
  rw [pairing_probe_one, pairing_probe_one, gr, proj_sum]

theorem tangency (z : S h.sum) :
    Tendsto (fun t => dist (coneAdd z (dilate t (S.probe h 1)))
      (coneAdd (S.gr h z) (dilate t (S.probe h 1)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, ⟨r, hlo, hhi⟩, hw⟩ := (dense_isScalarBound 0).exists_dist_lt z (half_pos hε)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (2*r)] with t ht hr
  rw [S.dilate_probe_one h ht, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have he : coneAdd w (S.probe h t) = coneAdd (S.gr h w) (S.probe h t) := by
    rw [coneAdd, S.midpoint_probe h hlo hhi hr]
    rfl
  refine lt_of_le_of_lt (dist_triangle _ (coneAdd w (S.probe h t)) _) ?_
  nth_rw 2 [he]
  refine lt_of_le_of_lt (add_le_add (dist_coneAdd_le ..) (dist_coneAdd_le ..)) ?_
  rw [dist_self, add_zero, add_zero, dist_comm (S.gr h w)]
  linarith [S.dist_gr_le h z w]

end OAI.NumberTheory.Langlands.LMS
