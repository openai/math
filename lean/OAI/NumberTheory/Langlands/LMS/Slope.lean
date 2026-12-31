module

public import OAI.NumberTheory.Langlands.LMS.Grading
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits
import Mathlib.Tactic.LinearCombination

/-!
# Distance slope of block grading

Distance to a sufficiently separated split probe (relative to the bounds of z)
is the same as for graded z. For the ray of probes (-t, 0),
this gives the slope by density. Thus the rank of a projection is metrically readable.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open Langlands

open _root_.Filter Topology Langlands.BTMetric
variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C} (h : A.Same B)
  {a x : S A} {b y : S B} {z : S h.sum}

theorem dist_sum_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) :
    dist z (S.sum h a b) = dist (S.gr h z) (S.sum h a b) := by
  rw [← dist_sup_inf, S.sup_sum_cut h h₁ h₂, S.inf_sum_cut h h₁ h₂, gr]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← mul_right_inj' h.sum.dim_ne_zero,
    dist_sum_sq, dist_sum_sq, dist_comm b]

theorem dist_shift_sum_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) (t : ℝ) :
    dist z (shift (S.sum h a b) t) = dist (S.gr h z) (shift (S.sum h a b) t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_shift_right_sq, dist_shift_right_sq,
    S.dist_sum_cut h h₁ h₂, rk_gr]

/-- Probe ray: translate the first block down. -/
def probe (t : ℝ) : S h.sum := S.sum h (shift 0 (-t)) 0

@[simp] theorem probe_zero : S.probe h 0 = 0 := by simp [probe]

theorem dist_probe_sq (s t : ℝ) :
    dist (S.probe h s) (S.probe h t) ^ 2 = (s - t)^2 * A.dim / h.sum.dim := by
  rw [eq_div_iff h.sum.dim_ne_zero, mul_comm, probe, probe, dist_sum_sq,
    dist_shift_shift_self]
  simp
  ring

theorem probe_norm : dist (S.probe h 1) 0 ^ 2 = A.dim / h.sum.dim := by
  simpa using S.dist_probe_sq h 1 0

theorem probe_isGeoRay : IsGeoRay (S.probe h) := by
  intro s t _ _
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_probe_sq, mul_pow, sq_abs, probe_zero,
    probe_norm]
  ring

theorem dist_probe_gr_of_bound {r t : ℝ}
    (h₁ : shift 0 (-r) ≤ z) (h₂ : z ≤ shift 0 r) (ht : 2 * r ≤ t) :
    dist z (S.probe h t) = dist (S.gr h z) (S.probe h t) := by
  rw [← S.sum_zero_zero h, ← sum_shift] at h₁ h₂
  have he : S.probe h t = shift (S.sum h (shift 0 (r-t)) (shift 0 r)) (-r) := by
    rw [probe, ← sum_shift, shift_shift, shift_shift, add_neg_cancel, shift_zero,
      show r-t+-r = -t by ring]
  rw [he]
  exact S.dist_shift_sum_cut h
    ((S.sum_mono h (shift_mono le_rfl (by linarith)) le_rfl).trans h₁) h₂ _

theorem dist_sum_probe_sq (x : S A) (y : S B) (t : ℝ) :
    h.sum.dim * dist (S.sum h x y) (S.probe h t) ^ 2 =
    h.sum.dim * dist (S.sum h x y) 0 ^ 2 + A.dim * (t ^ 2 + 2 * t * rk x) := by
  rw [← S.sum_zero_zero h, probe, dist_sum_sq, dist_sum_sq, dist_shift_right_sq, rk_zero, mass]
  ring

private theorem tendsto_slope_busemann (z : S h.sum) :
    Tendsto (fun t : ℝ => (dist z (S.probe h t) ^ 2 - t ^ 2 * (A.dim / h.sum.dim)) / (2 * t))
      atTop (𝓝 ((titsEnd (S.probe h)).busemann 0 z)) := by
  refine ((titsEnd (S.probe h)).tendsto_Q 0 z).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he := (S.probe_isGeoRay h).titsEnd_ray ht
  rw [probe_zero] at he
  rw [Tits.Q, he, (S.probe_isGeoRay h).speed, probe_zero, probe_norm]

theorem probe_busemann (z : S h.sum) :
    (titsEnd (S.probe h)).busemann 0 z = (A.dim / h.sum.dim) * rk (S.proj h z) := by
  refine (dense_isScalarBound (0 : S h.sum)).induction ?_ ?_ z
  · rintro w ⟨r, hlo, hhi⟩
    refine tendsto_nhds_unique (S.tendsto_slope_busemann h w) ?_
    have hl : Tendsto (fun t : ℝ => dist (S.gr h w) 0 ^ 2 / (2 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    rw [← zero_add ((A.dim / h.sum.dim) * rk (S.proj h w))]
    refine (hl.add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop (2*r), eventually_gt_atTop 0] with t ht ht'
    rw [S.dist_probe_gr_of_bound h hlo hhi ht, gr]
    have hd := h.sum.dim_pos
    field_simp
    linear_combination - S.dist_sum_probe_sq h (S.proj h w) (S.rest h w) t
  · exact isClosed_eq
      (continuous_iff_continuousAt.mpr fun _ =>
        tendsto_const_nhds.busemann tendsto_const_nhds tendsto_id)
      (continuous_const.mul (continuous_rk.comp (S.continuous_proj h)))

theorem tendsto_probe_slope (z : S h.sum) :
    Tendsto (fun t : ℝ => (dist z (S.probe h t) ^ 2 - t ^ 2 * (A.dim / h.sum.dim)) / (2 * t))
      atTop (𝓝 ((A.dim / h.sum.dim) * rk (S.proj h z))) := by
  rw [← probe_busemann]
  exact S.tendsto_slope_busemann ..

end OAI.NumberTheory.Langlands.LMS
