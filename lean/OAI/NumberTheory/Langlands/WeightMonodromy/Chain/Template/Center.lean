module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Params

/-!
# Chain sector geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set

namespace Template

variable {X : ℝ} {m j : ℕ} {a : Angle} {t : Template X} (h : Large X)

lemma anchor_eq (t : Template X) (m : ℕ) :
    t.anchor m = t.zone (t.center m 0) (rad X) := by simp [anchor, strip, breadth]

include h

/-- Distance of the prefix strip center from the drive center,
times prefix weight, is a conserved quantity. -/
lemma center_balance (t : Template X) (m j : ℕ) :
    weight X j * (t.center m j - (t.θ - gap X)) = weight X m * gap X := by
  rw [center, show weight X m = weight X j + (m - (j:ℝ)) by unfold weight; ring]
  field_simp [ne_of_gt (h.weight_pos j)]
  ring

lemma center_mix (t : Template X) (m j : ℕ) :
    weight X j * t.center m j + (t.θ - gap X) = weight X (j+1) * t.center m (j+1) := by
  have e := (t.center_balance h m j).trans (t.center_balance h m (j+1)).symm
  rw [weight_succ] at e ⊢
  linarith only [e]

lemma center_sep (t : Template X) (hj : j ≤ m) :
    gap X ≤ t.center m j - (t.θ - gap X) := by
  rw [← mul_le_mul_iff_right₀ (h.weight_pos j), t.center_balance h]
  exact mul_le_mul_of_nonneg_right (weight_mono hj) h.gap_pos.le

lemma center_step (t : Template X) (m j : ℕ) :
    weight X (j+1) * (t.center m j - t.center m (j+1)) = t.center m j - (t.θ - gap X) := by
  have e := t.center_mix h m j
  rw [weight_succ] at e ⊢
  linarith only [e]

lemma center_bound (t : Template X) (hm : (m : ℝ) ≤ X) (hj : j ≤ m) :
    |t.center m j - t.θ| ≤ drift X / 32 := by
  rw [abs_of_nonneg (by linarith only [t.center_sep h hj] : 0 ≤ t.center m j - t.θ),
      center, add_sub_cancel_left]
  calc
    _ ≤ X / ratio X * gap X := by
      apply mul_le_mul_of_nonneg_right _ h.gap_pos.le
      exact div_le_div₀ h.pos.le
        ((sub_le_self _ (Nat.cast_nonneg j)).trans hm) h.ratio_pos (ratio_le_weight j)
    _ = X * ratio X := by rw [gap_eq, ← mul_assoc, div_mul_cancel₀ _ h.ratio_pos.ne']
    _ ≤ X⁻¹ ^ 501 := h.mul_ip_le' le_rfl (show 501 < 1200 by decide)
    _ ≤ drift X / 32 :=
      (le_div_iff₀' (by norm_num)).mpr (h.mul_ip_le (by norm_num) (show 500 < 501 by decide))

lemma strip_width (ha : a ∈ t.strip m j) : |a.2 - t.center m j| ≤ 2 * rad X :=
  ((t.mem_zone.mp ha).2).trans (h.breadth_upper m j)

private lemma rad_tiny : 2 * rad X ≤ drift X / 32 := by
  rw [le_div_iff₀' (by norm_num), ← mul_assoc]
  exact h.mul_ip_le (by norm_num) (show 500 < 3200 by decide)

lemma strip_near (hm : (m : ℝ) ≤ X) (hj : j ≤ m) (ha : a ∈ t.strip m j) :
    |a.2 - t.θ| ≤ drift X / 16 := by
  refine (abs_sub_le a.2 (t.center m j) _).trans ?_
  refine (add_le_add ((strip_width h ha).trans (rad_tiny h)) (t.center_bound h hm hj)).trans ?_
  exact le_of_eq (by ring)

lemma home_near (ha : a ∈ t.home) : |a.2 - t.θ| ≤ drift X / 16 :=
  strip_near h (m := 0) (by simpa using h.pos.le) le_rfl (by rwa [strip_last])

lemma drive_near (ha : a ∈ t.drive) : |a.2 - t.θ| ≤ drift X / 16 := by
  refine (abs_sub_le a.2 (t.θ - gap X) _).trans ?_
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos h.gap_pos]
  have hw : 32 * gap X ≤ drift X :=
    h.mul_ip_le (by norm_num) (show 500 < 2400 by decide)
  linarith only [hw, rad_tiny h, h.rad_pos, (t.mem_zone.mp ha).2]

lemma near_inside (ht : |t.θ| ≤ 1 - drift X) (ha : |a.2 - t.θ| ≤ drift X / 16) :
    a ∈ arcOpen := by
  rw [mem_arcOpen]
  have := abs_add_le (a.2 - t.θ) t.θ
  rw [sub_add_cancel] at this
  linarith only [this, ht, ha, h.drift_pos]

lemma coord_near {z : ℝ} (ha : |a.2 - (t.θ + z * gap X)| ≤ rad X) :
    |t.coord a - z| ≤ drift X := by
  rw [coord, div_sub' h.gap_pos.ne', abs_div, abs_of_pos h.gap_pos, div_le_iff₀ h.gap_pos,
    sub_sub, mul_comm (gap X) z]
  refine ha.trans ?_
  rw [drift, gap, ← pow_add]
  exact h.ip_le (show 500 + 2400 ≤ 3200 by decide)

lemma coord_home' (ha : a ∈ t.home) : |t.coord a| ≤ drift X := by
  rw [← sub_zero (t.coord a)]
  apply coord_near h
  rw [zero_mul, add_zero]
  exact (t.mem_zone.mp ha).2

lemma coord_drive' (ha : a ∈ t.drive) : |t.coord a + 1| ≤ drift X := by
  rw [← sub_neg_eq_add]
  apply coord_near h
  rw [neg_one_mul]
  exact (t.mem_zone.mp ha).2

lemma coord_anchor' (ha : a ∈ t.anchor m) : |t.coord a - m / ratio X| ≤ drift X := by
  rw [anchor_eq, center, weight_zero, Nat.cast_zero, sub_zero] at ha
  exact coord_near h (t.mem_zone.mp ha).2

end Template

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
