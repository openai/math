module

public import OAI.Analysis.Harmonic.Subharmonic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open Complex Filter Metric Set InnerProductSpace
open scoped Topology

local notation "Re" => Complex.re

private abbrev tube (R : ℝ) : Set ℂ := {z | R ≤ ‖exp z - 1‖}

private theorem wrap_exp (z : ℂ) : exp (log (exp z)) = exp z :=
  Complex.exp_log (Complex.exp_ne_zero z)

private theorem re_lift (z : ℂ) : Re (log (exp z)) = Re z := by
  rw [log_re, norm_exp, Real.log_exp]

private theorem lift_le (z : ℂ) : ‖log (exp z)‖ ≤ |Re z| + Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [re_lift, log_im]
  gcongr
  exact abs_arg_le_pi _

private theorem nonpos_on_tube {f : ℂ → ℝ} {R C : ℝ} (hR : 0 < R)
    (h : Subharmonic f (tube R)) (per : ∀ z, f (log (exp z)) = f z)
    (edge : ∀ z, R = ‖exp z - 1‖ → f z ≤ 0)
    (far : ∀ z ∈ tube R, C ≤ |Re z| → f z ≤ 0) :
    ∀ z ∈ tube R, f z ≤ 0 := by
  intro x hx
  by_contra! hx'
  have ht : IsClosed (tube R) := isClosed_le continuous_const (by fun_prop)
  let K := closedBall (0 : ℂ) (C + Real.pi) ∩ tube R
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right ht
  have lift (z : ℂ) (hz : z ∈ tube R) (hz' : 0 < f z) : log (exp z) ∈ K := by
    have hr : |Re z| < C := lt_of_not_ge fun hf => hz'.not_ge (far z hz hf)
    constructor
    · rw [mem_closedBall, dist_zero_right]
      exact (lift_le z).trans (by gcongr)
    · change R ≤ _
      rw [wrap_exp]
      exact hz
  obtain ⟨a, ha, ha'⟩ := hK.exists_isMaxOn ⟨_, lift x hx hx'⟩ (h.continuousOn.mono inter_subset_right)
  have hapos : 0 < f a := hx'.trans_le (by simpa only [mem_ofPred, per] using ha' (lift x hx hx'))
  have top (z : ℂ) (hz : z ∈ tube R) : f z ≤ f a := by
    by_contra! he
    exact he.not_ge (by simpa only [mem_ofPred, per] using ha' (lift z hz (hapos.trans he)))
  let M := {z | z ∈ tube R ∧ f z = f a}
  have hM : IsClopen M := by
    have hopen : IsOpen M := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, ez⟩
      have hi : R < ‖exp z - 1‖ := lt_of_le_of_ne hz (by intro H; linarith [edge z H])
      have ht : tube R ∈ 𝓝 z := by
        have hc : ContinuousAt (fun w => ‖exp w - 1‖) z := by fun_prop
        exact mem_of_superset (hc (lt_mem_nhds hi)) (fun w hw => show R ≤ ‖exp w - 1‖ from le_of_lt hw)
      have hm : IsLocalMax f z := Filter.mem_of_superset ht fun w hw =>
        show f w ≤ f z from (top w hw).trans_eq ez.symm
      filter_upwards [ht, h.of_localMax (mem_interior_iff_mem_nhds.mpr ht) hm] with w hw he
      exact ⟨hw, he.trans ez⟩
    exact ⟨ht.isClosed_eq h.continuousOn continuousOn_const, hopen⟩
  have : 0 ∈ M := hM.eq_univ ⟨a, ha.2, rfl⟩ ▸ mem_univ _
  exact hR.not_ge (by simpa using show R ≤ ‖exp 0 - 1‖ from this.1)

private def wall (R : ℝ) (z : ℂ) : ℝ :=
  2 * (Real.log ‖exp z - 1‖ - Real.log R + 1) - Re z

private theorem wall_harmonic {R : ℝ} (hR : 0 < R) :
    HarmonicOnNhd (wall R) (tube R) := by
  intro z hz
  have hp : HarmonicAt (fun t => Real.log ‖exp t - 1‖) z :=
    AnalyticAt.harmonicAt_log_norm (by fun_prop) (norm_pos_iff.mp (hR.trans_le hz))
  exact (((hp.sub (harmonicAt_const (Real.log R))).add
    (harmonicAt_const 1)).const_smul (c := 2)).sub analyticAt_id.harmonicAt_re

private theorem wall_ge {R : ℝ} (hR : 0 < R) (hs : R ≤ 1)
    (z : ℂ) (hz : z ∈ tube R) : |Re z| ≤ wall R z := by
  change R ≤ ‖exp z - 1‖ at hz
  have hc : ‖exp z‖ * R ≤ ‖exp z - 1‖ * 2 := by
    calc
      _ ≤ (‖exp z - 1‖ + 1) * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        simpa using norm_add_le (exp z - 1) 1
      _ ≤ _ := by nlinarith [norm_nonneg (exp z - 1)]
  rw [norm_exp] at hc
  have hc' := Real.log_le_log (mul_pos (Real.exp_pos _) hR) hc
  rw [Real.log_mul (by positivity) hR.ne', Real.log_exp,
    Real.log_mul (hR.trans_le hz).ne' (by norm_num)] at hc'
  unfold wall
  rw [abs_le]
  constructor <;> linarith [Real.log_le_log hR hz,
    Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

/-- On the cylindrical imaginary-axis circle we are controlled by the value
on a small disk, plus (growth slope) times (log inverse radius), regardless of
additive growth constant. -/
theorem corona {f : ℂ → ℝ}
    (h : Subharmonic f univ) (per : ∀ z w, exp z = exp w → f z = f w)
    {b : ℝ} (hb : 0 < b) (growth : ∃ C, ∀ z, f z ≤ C + b * ‖z‖)
    {R D : ℝ} (hR : 0 < R) (hs : R ≤ 1 / 2) (small : ∀ z, ‖z‖ ≤ 2 * R → f z ≤ D) :
    ∀ z, Re z = 0 → f z ≤ D + 4 * b * (2 - Real.log R) := by
  have hs' : R ≤ 1 := by linarith
  have wrap z : f (log (exp z)) = f z := per _ _ (wrap_exp _)
  have close z (hz : ‖exp z - 1‖ ≤ R) : f z ≤ D := by
    rw [← wrap]
    apply small
    have := norm_log_one_add_half_le_self (hz.trans hs)
    rw [add_sub_cancel] at this
    linarith
  obtain ⟨C, hC⟩ := growth
  let g (z : ℂ) := f z + -D + (-2 * b) * wall R z
  have hcmp : ∀ z ∈ tube R, g z ≤ 0 := by
    apply nonpos_on_tube (C := (C - D) / b + Real.pi) hR
    · exact ((h.mono (subset_univ _)).add_const _).add
        (Subharmonic.harmonicOnNhd fun z hz => ((wall_harmonic hR z hz).const_smul (c := -2 * b)))
    · intro z
      simp only [g, wrap, wall, re_lift, wrap_exp]
    · intro z hz
      exact add_nonpos (by linarith [close z hz.ge]) (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) ((abs_nonneg _).trans (wall_ge hR hs' z hz.le)))
    · intro z hz hfar
      rw [← le_sub_iff_add_le, div_le_iff₀ hb] at hfar
      have hx := hC (log (exp z))
      rw [wrap] at hx
      dsimp [g]
      nlinarith [mul_le_mul_of_nonneg_left (wall_ge hR hs' z hz) hb.le,
        mul_le_mul_of_nonneg_left (lift_le z) hb.le]
  intro z hz
  rcases le_total R ‖exp z - 1‖ with hfar|hnear
  · have hn : ‖exp z - 1‖ ≤ 1 + 1 := by
      simpa [norm_exp, hz] using norm_sub_le (exp z) 1
    have hw : wall R z ≤ 2 * (2 - Real.log R) := by
      unfold wall
      linarith [Real.log_le_sub_one_of_pos (hR.trans_le hfar)]
    have hg := hcmp z hfar
    dsimp [g] at hg
    nlinarith [mul_le_mul_of_nonneg_left hw hb.le]
  · exact (close z hnear).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (by linarith [Real.log_nonpos hR.le hs'])))

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
