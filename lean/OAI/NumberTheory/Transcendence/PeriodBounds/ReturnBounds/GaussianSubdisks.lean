module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
import all OAI.NumberTheory.Transcendence.Arith.AlgHeight.AnalyticGraphHeight
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.FamilyBounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.MatrixBounds

/-!
# Cropping to a Gaussian subdisk

The rounding argument in `Arith.AlgHeight.AnalyticGraphHeight` gives a subdisk
with Gaussian rational center and controlled height.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Crop

open Arith Real Metric
open scoped IntermediateField

private lemma gaussian_round (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ + 1 ≤ exp r) :
    ∃ w ∈ ℚ⟮Complex.I⟯, ‖w - z‖ ≤ 1 ∧
      OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost (fun _ : Unit => w) ((4+r) * ((4+r) * imaginaryUnitHeightCost)) := by
  let a := round z.re
  let b := round z.im
  let w := a + b * Complex.I
  have h : ‖w - z‖ ≤ 1 := by
    rw [norm_sub_rev]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [w,a,b] using ((add_le_add (abs_sub_round z.re) (abs_sub_round z.im)).trans
      (show 1/2 + 1/2 ≤ (1 : ℝ) by norm_num))
  have hn : ‖w‖ ≤ exp r := by linarith [norm_sub_norm_le w z]
  have ha : ‖a‖ ≤ exp r := by simpa [w,Int.norm_eq_abs] using (Complex.abs_re_le_norm w).trans hn
  have hb : ‖b‖ ≤ exp r := by simpa [w,Int.norm_eq_abs] using (Complex.abs_im_le_norm w).trans hn
  have hw : w ∈ ℚ⟮Complex.I⟯ :=
    add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) (IntermediateField.mem_adjoin_simple_self ℚ _))
  exact ⟨w, hw, h, (hasBoundedHeightCost_intCast (fun _ : Unit => a) hr (fun _ => ha)).add
    ((hasBoundedHeightCost_intCast (fun _ => b) hr (fun _ => hb)).mul hasBoundedHeightCost_I)⟩

noncomputable section

public def price (H : ℝ) : ℝ :=
  max (coordinateHeightBound H * (coordinateHeightBound H * (coordinateHeightBound H * imaginaryUnitHeightCost))) (coordinateHeightBound H)

public lemma little_price {s : Stage} {H : ℕ → ℝ} (h : s.Little H) :
    s.Little (fun n => price (H n)) :=
  have p : s.Little (fun n => coordinateHeightBound (H n)) :=
    (s.little_const _).add (((s.little_const _).mul h).add (s.little_const _))
  (p.mul (p.mul (p.mul (s.little_const _)))).max p

public lemma inside {ι : Type} [Fintype ι] {H : ℝ} (hH : 0 ≤ H) {c : ι → ℂ}
    (hc : ‖c‖ ≤ exp H) :
    ∃ a r, 0 < r ∧ Gaussian (price H) a r ∧ ball a r ⊆ ball c (exp (-H)) := by
  let m := ⌈4 * exp H⌉₊
  have m1 : 4 * exp H ≤ m := Nat.le_ceil _
  have mpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m1
  have mne : (m : ℂ) ≠ 0 := by exact_mod_cast mpos.ne'
  have hh := one_le_exp hH
  have m2 : m * exp H + 1 ≤ exp (2 * H + 6) := by
    rw [two_mul, exp_add, exp_add]
    have : (m : ℝ) < 4 * exp H + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 6) (sq_nonneg (exp H))]
  have choices (i : ι) :=
    gaussian_round ((m : ℂ)*c i) (r := 2 * H + 6) (by positivity) (by
      rw [norm_mul, Complex.norm_natCast]
      apply le_trans _ m2
      gcongr
      exact (norm_le_pi_norm c i).trans hc)
  choose w mem err hw using choices
  have f : OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost (fun _ : Unit => (m : ℂ)⁻¹) (coordinateHeightBound H) := by
    apply hasBoundedHeightCost_inv_natCast _ (by positivity)
    exact (le_mul_of_one_le_right mpos.le hh).trans
      ((le_add_of_nonneg_right zero_le_one).trans m2)
  refine ⟨fun i => (m : ℂ)⁻¹ * w i, _, inv_pos.mpr mpos, ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩, ?_⟩
  · exact mul_mem (inv_mem (natCast_mem ..)) (mem i)
  · exact ⟨(m : ℚ)⁻¹, by simp⟩
  · exact (f.mul (hw i)).height.trans (le_max_left ..)
  · push_cast
    exact f.height.trans (le_max_right ..)
  · apply ball_subset_ball'
    rw [exp_neg]
    suffices _ ≤ (m : ℝ)⁻¹ by
      refine (add_le_add_right this _).trans ?_
      field_simp
      linarith
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [← mul_le_mul_iff_right₀ mpos, mul_inv_cancel₀ mpos.ne',
      ← Complex.norm_natCast, ← norm_mul, Pi.sub_apply, mul_sub, mul_inv_cancel_left₀ mne]
    exact err i

end

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Crop
