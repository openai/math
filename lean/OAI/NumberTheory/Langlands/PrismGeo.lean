module

public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.Weight.BTWeight
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Geodesic rays of a prism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

section
variable [MetricSpace X] [BTMetric X]

theorem isGeoRay_weight {c : PosReal} {f : ℝ → Weight c X} :
    IsGeoRay f ↔ IsGeoRay (fun t => (f t).val) := by
  simp only [IsGeoRay, Weight.dist_eq]
  conv_lhs => enter [s, t, _, _, 2]; rw [mul_left_comm]
  simp only [mul_right_inj' (Real.sqrt_pos.mpr c.2).ne']

theorem IsGeoRay.weight {f : ℝ → X} (h : IsGeoRay f) (c : PosReal) :
    IsGeoRay (fun t => (⟨f t⟩ : Weight c X)) :=
  isGeoRay_weight.mpr h

theorem IsGeoRay.val {c : PosReal} {f : ℝ → Weight c X} (h : IsGeoRay f) :
    IsGeoRay (fun t => (f t).val) := isGeoRay_weight.mp h

end


namespace Prism

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] [RankCC X]
variable {o : X} (R : Prism L o) {F : Score L}

theorem isGeoRay [MetricSpace X] [BTMetric X]
    {f : ℝ → X} (h : ∀ t, 0 ≤ t → R.Sends (F.scale t) (f t)) :
    IsGeoRay f := by
  have speed t (ht : 0 ≤ t) : dist (f t) o = t * F.d2 0 := by
    rw [dist_eq_d₂, (h t ht).d₂_base, ← Score.d2_scale _ _ ht, Score.zero_scale]

  have e : f 0 = o := dist_eq_zero.mp (by rw [speed _ le_rfl, zero_mul])
  intro s t hs ht
  rw [e, speed _ zero_le_one, one_mul]
  apply le_antisymm
  · rw [dist_eq_d₂, ← F.d2_scale_scale hs ht]
    exact (h _ hs).d₂_le (h _ ht)
  · have b := abs_dist_sub_le (f s) (f t) o
    rw [speed _ hs, speed _ ht, ← sub_mul, abs_mul] at b
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) b


variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
variable (Q : Prism M o) {G : Score M}
open _root_.Filter Topology

omit [CutOK L] in
/-- If two prisms specialize respective scores along the same ray,
then the corresponding rectangles are equal at all widths. -/
private theorem rect_le_of_ray
    (h : ∀ t, 0 < t → ∃ x, R.Sends (F.scale t) x ∧ Q.Sends (G.scale t) x)
    (w : PosReal) (u : ℝ) :
    R.rect w (F.ge u) ≤ Q.rect w (G.ge u) := by
  have cross (s) (hs : s < u) : R.rect w (F.ge u) ≤ Q.rect w (G.gt s) := by
    let t := w.val / (u - s)
    have ht : 0 < t := div_pos w.2 (sub_pos.mpr hs)
    obtain ⟨x, f, g⟩ := h t ht
    have l := (f.le_iff_cross g).mp le_rfl (s*t) (u*t) (mul_lt_mul_of_pos_right hs ht)
    have e : u*t - s*t = (w:ℝ) := by
      rw [← sub_mul]
      exact mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
    rw [R.strip_eq_shift e, Q.strip_eq_shift e, shift_le_shift_iff, Score.ge_scale _ ht,
      Score.gt_scale _ ht, mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne'] at l
    exact l
  let := Ranked.metricSpace M
  apply sup_eq_right.mp
  refine (eq_of_le_of_rk_ge le_sup_right ?_).symm
  rw [Q.rk_rect]
  refine ge_of_tendsto (continuous_rk.continuousAt.tendsto.comp (G.tendsto_gt_left u)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change _ ≤ rk (G.gt s)
  rw [← Q.rk_rect w]
  exact rk_mono (sup_le (cross s hs) (Q.rect_mono w (G.ge_le_gt hs)))

/-- If two prisms specialize respective scores along the same ray,
then the corresponding rectangles are equal at all widths. -/
theorem rect_eq_of_ray
    (h : ∀ t, 0 < t → ∃ x, R.Sends (F.scale t) x ∧ Q.Sends (G.scale t) x)
    (w : PosReal) (u : ℝ) :
    R.rect w (F.ge u) = Q.rect w (G.ge u) :=
  le_antisymm (R.rect_le_of_ray Q h w u) (Q.rect_le_of_ray R
    (fun t ht => (h t ht).imp fun _ p => p.symm) w u)

end Prism

section

open MeasureTheory

variable [MetricSpace X] [BTMetric X] [BT.Flat X]

private theorem displacement_interp_left' (x y : X) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    displacement x (interp x y s) = (displacement x y).map (s * ·) := by
  rw [BT.interp_eq_apt]
  simpa [Ramp.mix_apply _ _ hs hs'] using
    BT.displacement_apt x y 0 ((0:Ramp).mix .id s)

/-- A geodesic can branch, but the displacement velocity law is determined
anywhere on the initial segment. -/
theorem IsGeoRay.displacement_radial {f : ℝ → X} (hf : IsGeoRay f)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    displacement (f 0) (f t) = (displacement (f 0) (f r)).map (t/r * ·) := by
  have := BT.cat X
  rcases le_total t r with h|h
  · rw [← hf.interp_zero ht h,
      displacement_interp_left' _ _ (by positivity) ((div_le_one hr).mpr h)]
  · have ht' := hr.trans_le h
    rw [← hf.interp_zero hr.le h,
      displacement_interp_left' _ _ (by positivity) ((div_le_one ht').mpr h),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rw [show (t/r * ·) ∘ (r/t * ·) = id by ext; simp only [Function.comp_apply, id_eq]; field_simp]
    rw [Measure.map_id]

theorem Prism.Sends.displacement_radial {f : ℝ → X} [RankCC X]
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {x : X} {R : Prism L x} {F : Score L} {r : ℝ}
    (h : R.Sends (F.scale r) (f r)) (hr : 0 < r) (hf : IsGeoRay f) (hf0 : f 0 = x)
    {t : ℝ} (ht : 0 ≤ t) :
    displacement x (f t) = F.law.map (t * ·) := by
  subst x
  have e : (F.scale r).law = F.law.map (r * ·) := (F.realizes.scale hr.le).law
  rw [hf.displacement_radial hr ht, h.displacement, e, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext
  rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

theorem IsGeoRay.displacement_between {f : ℝ → X} (hf : IsGeoRay f)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    displacement (f s) (f t) = (displacement (f 0) (f 1)).map ((t - s) * ·) := by
  have := BT.cat X
  obtain ⟨r,hs',ht'⟩ := exists_gt (max s t) |>.imp fun r h => max_lt_iff.mp h
  have hr := hs.trans_lt hs'
  rw [← hf.interp_zero hs hs'.le, ← hf.interp_zero ht ht'.le, BT.interp_eq_apt, BT.interp_eq_apt,
    BT.displacement_apt, hf.displacement_radial zero_lt_one hr.le]
  simp_rw [Ramp.mix_apply _ _ (div_nonneg ht hr.le) ((div_le_one hr).mpr ht'.le),
    Ramp.mix_apply _ _ (div_nonneg hs hr.le) ((div_le_one hr).mpr hs'.le),
    Ramp.zero_apply, Ramp.id_apply, mul_zero, zero_add]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext
  rw [Function.comp_apply, ← sub_mul, ← sub_div, div_one, ← mul_assoc,
    div_mul_cancel₀ _ hr.ne']

end

end OAI.NumberTheory.Langlands
