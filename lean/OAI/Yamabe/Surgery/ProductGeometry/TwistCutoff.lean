module

public import OAI.Yamabe.Surgery.ToricCorner.PitchScale
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

public section
open Set Filter Topology
open scoped ContDiff
noncomputable section

namespace Yamabe.Surgery.ProductGeometry.DehnTwist

private def step (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

private theorem step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem step_left {x : ℝ} (hx : x ≤ 1 / 3) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_right {x : ℝ} (hx : 2 / 3 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem step_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv step x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((step_smooth.continuous_deriv (by simp)).continuousOn)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have h : step =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hx).mono fun y hy => step_left (by linarith)
    rw [h.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt x 1 with hx' | hx'
  · exact (hC x ⟨hx, hx'⟩).trans (le_max_left _ _)
  · have h : step =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds hx').mono fun y hy => step_right (by linarith)
    rw [h.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

open ToricCorner

/-- Slow cutoff, 1 on the deep side and 0 on the shallow side. -/
def twistCutoff (R a b u : ℝ) : ℝ :=
  if 0 < u then step ((-Real.log u - a * R) / ((b - a) * R)) else 1

theorem twistCutoff_mem (R a b u : ℝ) : twistCutoff R a b u ∈ Icc 0 1 := by
  unfold twistCutoff
  split
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

variable {R a b u : ℝ}

private theorem twistCutoff_one' (hR : 0 < R) (hab : a < b)
    (hu : u ≤ thin R ((a + 2 * b) / 3)) : twistCutoff R a b u = 1 := by
  unfold twistCutoff
  split
  next h =>
    apply step_right
    rw [le_div_iff₀ (mul_pos (sub_pos.mpr hab) hR)]
    have := Real.log_le_log h hu
    rw [thin, Real.log_exp] at this
    linarith
  next => rfl

theorem twistCutoff_one (hR : 0 < R) (hab : a < b) (hu : u ≤ thin R b) :
    twistCutoff R a b =ᶠ[𝓝 u] fun _ => 1 := by
  have h' : u < thin R ((a + 2 * b) / 3) :=
    hu.trans_lt (thin_strictAnti hR (by linarith))
  filter_upwards [gt_mem_nhds h'] with x hx
  exact twistCutoff_one' hR hab hx.le

theorem twistCutoff_zero (hR : 0 < R) (hab : a < b) (hu : thin R a ≤ u) :
    twistCutoff R a b =ᶠ[𝓝 u] fun _ => 0 := by
  have h' : thin R ((2 * a + b) / 3) < u :=
    lt_of_lt_of_le (thin_strictAnti hR (by linarith)) hu
  filter_upwards [lt_mem_nhds h'] with x hx
  rw [twistCutoff, ite_eq_left ((thin_pos _ _).trans hx)]
  apply step_left
  rw [div_le_iff₀ (mul_pos (sub_pos.mpr hab) hR)]
  have := Real.log_le_log (thin_pos _ _) hx.le
  rw [thin, Real.log_exp] at this
  linarith

private theorem twistCutoff_pos (R a b : ℝ) (hu : 0 < u) :
    twistCutoff R a b =ᶠ[𝓝 u] fun t => step ((-Real.log t - a * R) / ((b - a) * R)) := by
  filter_upwards [lt_mem_nhds hu] with t ht
  exact ite_eq_left ht

theorem twistCutoff_smooth (hR : 0 < R) (hab : a < b) : ContDiff ℝ ∞ (twistCutoff R a b) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  rcases le_or_gt u 0 with hu | hu
  · exact contDiffAt_const.congr_of_eventuallyEq (twistCutoff_one hR hab (hu.trans (thin_pos _ _).le))
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (twistCutoff_pos R a b hu)
    exact step_smooth.contDiffAt.comp u (by fun_prop (disch := positivity))

theorem twistCutoff_bound : ∃ C : ℝ, 0 < C ∧ ∀ {R a b : ℝ}, 0 < R → a < b → ∀ u,
    |u * deriv (twistCutoff R a b) u| ≤ C / ((b - a) * R) := by
  obtain ⟨C, hC, hCs⟩ := step_bound
  refine ⟨C, hC, fun {R a b} hR hab u => ?_⟩
  have hden := mul_pos (sub_pos.mpr hab) hR
  rcases le_or_gt u 0 with hu | hu
  · rw [(twistCutoff_one hR hab (hu.trans (thin_pos _ _).le)).deriv_eq, deriv_const, mul_zero, abs_zero]
    exact div_nonneg hC.le hden.le
  · let v := (-Real.log u - a * R) / ((b - a) * R)
    have hd := (((Real.hasDerivAt_log hu.ne').neg.sub_const (a * R)).div_const ((b - a) * R))
    have hd' := (step_smooth.differentiable (by simp) v).hasDerivAt.comp u hd
    have heq : u * deriv (twistCutoff R a b) u = -(deriv step v / ((b - a) * R)) := by
      rw [(hd'.congr_of_eventuallyEq (twistCutoff_pos R a b hu)).deriv]
      field_simp
    rw [heq, abs_neg, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (hCs _) hden.le

theorem eventually_twistCutoff (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u, |u * deriv (twistCutoff R a b) u| ≤ ε := by
  obtain ⟨C, _, hC⟩ := twistCutoff_bound
  have hb := sub_pos.mpr hab
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (C / (ε * (b - a)))] with R hR hR'
  intro u
  refine (hC hR hab u).trans ?_
  rw [div_le_iff₀ (mul_pos hb hR)]
  rw [div_le_iff₀ (mul_pos hε hb)] at hR'
  linarith

end Yamabe.Surgery.ProductGeometry.DehnTwist

end

end

end OAI
