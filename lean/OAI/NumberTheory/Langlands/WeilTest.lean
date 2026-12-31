module

public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.Analysis.Langlands.FourierBasic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Langlands.AngularSchwartzTransform

/-!
# Properties of test functions for the explicit formula
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate ContDiff

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

theorem laplace_vertical (f : ℝ → ℂ) (σ t : ℝ) :
    laplace f (σ + I*t) = angFT (fun x : ℝ ↦ exp (σ*x) * f x) t :=
  (congrArg (laplace f) (add_comm _ _)).trans (laplace_exp_smul _ _ _).symm

theorem continuous_laplace_vertical (f : ℝ → ℂ) (σ : ℝ) :
    Continuous (fun t : ℝ ↦ laplace f (σ + I*t)) := by
  simp only [laplace_vertical]
  exact continuous_angFT _

namespace IsWeilTest

variable {f g : ℝ → ℂ}

theorem laplaceIntegrable (hf : IsWeilTest f) (z : ℂ) : LaplaceIntegrable f z := by
  unfold LaplaceIntegrable
  apply Continuous.integrable_of_hasCompactSupport
  · have := hf.continuous; fun_prop
  · exact hf.hasCompactSupport.smul_left (f := fun x : ℝ ↦ exp (z * x))

theorem add (hf : IsWeilTest f) (hg : IsWeilTest g) : IsWeilTest (fun x ↦ f x + g x) where
  continuous := hf.continuous.add hg.continuous
  hasCompactSupport := hf.hasCompactSupport.add hg.hasCompactSupport
  lip := by
    obtain ⟨C, hC, h⟩ := hf.lip
    obtain ⟨D, hD, k⟩ := hg.lip
    refine ⟨C+D, add_pos hC hD, fun x ↦ ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (h x) (k x))
  decay σ := by
    obtain ⟨C, hC, h⟩ := hf.decay σ
    obtain ⟨D, hD, k⟩ := hg.decay σ
    refine ⟨C+D, add_pos hC hD, fun t ↦ ?_⟩
    rw [laplace_add (hf.laplaceIntegrable _) (hg.laplaceIntegrable _), add_div]
    exact (norm_add_le ..).trans (add_le_add (h t) (k t))

theorem const_mul (hf : IsWeilTest f) (c : ℂ) : IsWeilTest (fun x ↦ c * f x) where
  continuous := continuous_const.mul hf.continuous
  hasCompactSupport := hf.hasCompactSupport.mul_left
  lip := by
    obtain ⟨C, hC, h⟩ := hf.lip
    refine ⟨(‖c‖ + 1)*C, by positivity, fun x ↦ ?_⟩
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (h x) (norm_nonneg _) (by positivity)
  decay σ := by
    obtain ⟨C, hC, h⟩ := hf.decay σ
    refine ⟨(‖c‖ + 1)*C, by positivity, fun t ↦ ?_⟩
    rw [laplace_const_mul, norm_mul, mul_div_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (h t) (norm_nonneg _) (by positivity)

theorem neg (hf : IsWeilTest f) : IsWeilTest (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

theorem sub (hf : IsWeilTest f) (hg : IsWeilTest g) : IsWeilTest (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem comp_neg (hf : IsWeilTest f) : IsWeilTest (fun x ↦ f (-x)) where
  continuous := hf.continuous.comp continuous_neg
  hasCompactSupport := hf.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
  lip := by
    obtain ⟨C, hC, h⟩ := hf.lip
    exact ⟨C, hC, fun x ↦ by simpa using h (-x)⟩
  decay σ := by
    obtain ⟨C, hC, h⟩ := hf.decay (-σ)
    refine ⟨C, hC, fun t ↦ ?_⟩
    rw [laplace_comp_neg, neg_add]
    simpa using h (-t)

theorem «conj» (hf : IsWeilTest f) : IsWeilTest (fun x ↦ conj (f x)) where
  continuous := continuous_conj.comp hf.continuous
  hasCompactSupport := hf.hasCompactSupport.comp_left (map_zero _)
  lip := by simpa only [← map_sub, norm_conj] using hf.lip
  decay σ := by
    obtain ⟨C, hC, h⟩ := hf.decay σ
    refine ⟨C, hC, fun t ↦ ?_⟩
    rw [laplace_conj, norm_conj]
    simpa using h (-t)

theorem of_contDiff (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : IsWeilTest f where
  continuous := hf.continuous
  hasCompactSupport := hc
  lip := by
    obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
    refine ⟨C + 1, by positivity, fun x ↦ ?_⟩
    have h : ‖f x - f 0‖ ≤ C * |x| := by
      simpa [dist_eq_norm] using hC.dist_le_mul x 0
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
  decay σ := by
    have hs : HasCompactSupport (fun x : ℝ ↦ exp (σ*x) * f x) := hc.mul_left
    have hr : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := ofRealCLM.contDiff
    let g := angFTCLM (hs.toSchwartzMap (by fun_prop))
    obtain ⟨C, hC, h⟩ := g.decay 0 0
    obtain ⟨D, hD, k⟩ := g.decay 2 0
    refine ⟨C+D, add_pos hC hD, fun t ↦ ?_⟩
    rw [laplace_vertical, le_div_iff₀ (by positivity), mul_comm, add_mul]
    change 1 * ‖g t‖ + t ^ 2 * ‖g t‖ ≤ C+D
    simpa using add_le_add (h t) (k t)

theorem zero : IsWeilTest (fun _ ↦ 0) :=
  of_contDiff contDiff_const HasCompactSupport.zero

theorem decay_rpow (hf : IsWeilTest f) (σ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, ‖laplace f (σ + I*t)‖ ≤ C * (1+|t|)^(-(2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hf.decay σ
  refine ⟨C*2, by positivity, fun t ↦ (h t).trans ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  nlinarith [sq_abs t, sq_nonneg (1 - |t|)]

theorem integrable_norm_laplace_mul_rpow (hf : IsWeilTest f) (σ : ℝ) {r : ℝ} (hr : r < 1) :
    Integrable (fun t : ℝ ↦ ‖laplace f (σ + I*t)‖ * (1+|t|)^r) := by
  obtain ⟨C, -, h⟩ := hf.decay_rpow σ
  have hi : Integrable (fun t : ℝ ↦ (1+|t|)^(-(2-r))) :=
    integrable_one_add_norm (by rw [Module.finrank_self, Nat.cast_one]; linarith)
  apply (hi.const_mul C).mono'
  · exact ((continuous_laplace_vertical _ _).norm.mul
      ((continuous_const.add continuous_id'.abs).rpow_const (fun t ↦ .inl (show 1 + |t| ≠ 0 by positivity))))
      |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity), show -(2-r) = -2 + r by ring,
        Real.rpow_add (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h t) (by positivity))

theorem integrable_laplace (hf : IsWeilTest f) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ laplace f (σ + I*t)) := by
  rw [← integrable_norm_iff (continuous_laplace_vertical _ _).aestronglyMeasurable]
  simpa using hf.integrable_norm_laplace_mul_rpow σ zero_lt_one

theorem integrable_norm_laplace_mul_log (hf : IsWeilTest f) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ ‖laplace f (σ + I*t)‖ * Real.log (2+|t|)) := by
  have hi := hf.integrable_norm_laplace_mul_rpow σ (r := 1/2) (by norm_num)
  apply (hi.mul_const ((2:ℝ)^(1/2:ℝ) / (1/2))).mono'
  · exact ((continuous_laplace_vertical _ _).norm.mul
      ((continuous_const.add continuous_id'.abs).log (fun t ↦ show 2 + |t| ≠ 0 by positivity))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    have hl := Real.log_nonneg (show 1 ≤ 2+|t| by linarith [abs_nonneg t])
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Real.log_le_rpow_div (by positivity) (show (0:ℝ) < 1/2 by norm_num)).trans ?_
    rw [← mul_div_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by positivity))
      (by positivity)

end IsWeilTest

end OAI.NumberTheory.Langlands
