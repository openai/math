module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Uniform cut control for Gaussian flags

A Gaussian law in the variance range of interest gives Lipschitz
continuity in threshold. Integrated cut error then controls worst-case
cut error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open MeasureTheory ProbabilityTheory Real OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

variable {v : ℝ≥0}

lemma gaussian_set_le (hv : 1 ≤ v) (s : Set ℝ) : gaussianReal 0 v s ≤ volume s := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  rw [gaussianReal_apply _ (zero_lt_one.trans_le hv).ne']
  refine le_trans (b := ∫⁻ _ in s, 1) (lintegral_mono fun x => ?_) (by simp)
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
  refine OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ?_ (by positivity) (exp_le_one_iff.mpr ?_)
  · refine inv_le_one_of_one_le₀ (one_le_sqrt.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith [two_le_pi]) hv'
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)


lemma gaussian_tail_diff (hv : 1 ≤ v) {a b : ℝ} (h : a ≤ b) :
    (gaussianReal 0 v).real (Set.Ici a) - (gaussianReal 0 v).real (Set.Ici b) ≤ b - a := by
  rw [← measureReal_sdiff (Set.Ici_subset_Ici.mpr h) measurableSet_Ici, Set.Ici_sdiff_Ici]
  refine le_trans (b := volume.real (Set.Ico a b))
    (ENNReal.toReal_mono (by simp) (gaussian_set_le hv _)) ?_
  rw [volume_real_Ico]
  exact max_le le_rfl (sub_nonneg.mpr h)

variable {X : Type*} [Flags X] [CutTheory X] {x y : X}

lemma gaussian_cut_lip (hv : 1 ≤ v) (hx : displ 0 x = gaussianReal 0 v) {a b : ℝ} (h : a ≤ b) :
    dist (cut x a) (cut x b) ≤ b - a := by
  rw [dist_comm, dist_rank_of_le (antitone_cut x h), ← tail_displ, ← tail_displ, hx]
  exact gaussian_tail_diff hv h

lemma gaussian_cut_sq (hv : 1 ≤ v) (hx : displ 0 x = gaussianReal 0 v)
    (hy : displ 0 y = gaussianReal 0 v) (t : ℝ) :
    dist (cut x t) (cut y t)^2 ≤ 8 * d1 x y := by
  let d := dist (cut x t) (cut y t)
  have hd : 0 ≤ d := dist_nonneg
  have hh : d/4 * (d/2) ≤ d1 x y := by
    rw [← integral_dist_cut]
    refine le_trans (b := ∫ _ in Set.Icc t (t + d/4), d/2) ?_ ?_
    · simp [volume_real_Icc,show 0 ≤ d/4 by positivity]
    refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc t (t + d/4))
      (integrable_dist_cut x y) (.of_forall fun _ => dist_nonneg))
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_dist_cut x y).integrableOn measurableSet_Icc
    intro u hu
    have h := dist_triangle4 (cut x t) (cut x u) (cut y u) (cut y t)
    rw [dist_comm (cut y u)] at h
    linarith [gaussian_cut_lip hv hx hu.1, gaussian_cut_lip hv hy hu.1, hu.2]
  show d^2 ≤ 8 * d1 x y
  linarith

lemma gaussian_cut_le (hv : 1 ≤ v) (hx : displ 0 x = gaussianReal 0 v)
    (hy : displ 0 y = gaussianReal 0 v) (hr : rate X = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : 8 * dist x y ≤ ε^2) (t : ℝ) :
    dist (cut x t) (cut y t) ≤ ε := by
  apply le_of_sq_le_sq _ hε
  refine (gaussian_cut_sq hv hx hy t).trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans h)
  simpa [hr] using d1_le x y

end OAI.NumberTheory.ShaFiniteness.Arch
