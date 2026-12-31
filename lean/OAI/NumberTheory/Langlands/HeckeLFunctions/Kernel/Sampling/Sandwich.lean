module

import Mathlib.Topology.UrysohnsLemma
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Band
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.FullBand
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Upper
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier majorization

Paper 3, nuclear criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ContDiff

variable {ε : ℝ}

lemma uniform_approx {g : ℝ → ℂ} (hc : Continuous g) (hs : HasCompactSupport g) (hε : 0 < ε) :
    ∃ h, Test h ∧ ∀ t, ‖𝓕 h t - g t‖ ≤ ε := by
  obtain ⟨q, ch, cq, s⟩ := hc.exists_contDiff_approx ⊤ continuous_const (fun _ ↦ half_pos hε)
  have hq : Test q := ⟨ch, HasCompactSupport.of_support_subset_isCompact hs (s.trans (subset_tsupport g))⟩
  have i : Integrable (𝓕⁻ q) := by
    simp_rw [show 𝓕⁻ q = fun x ↦ 𝓕 q (-x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact hq.int_fourier.comp_neg
  obtain ⟨h, K, c, e⟩ := (memLp_one_iff_integrable.mpr i).exist_eLpNorm_sub_le (by simp) le_rfl (half_pos hε)
  have hh : Test h := ⟨c, K⟩
  refine ⟨h, hh, fun t ↦ (norm_sub_le_norm_sub_add_norm_sub _ (q t) _).trans ?_⟩
  refine (add_le_add ?_ ((dist_eq_norm ..).symm.trans_lt (cq t)).le).trans
    (add_halves ε).le
  rw [norm_sub_rev, ← hq.cont.fourier_fourierInv_eq hq.int hq.int_fourier, ← fourier_sub i hh.int]
  apply (norm_fourier_le ..).trans
  rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le]
  change ENNReal.ofReal (∫ x, ‖(𝓕⁻ q - h) x‖) ≤ _
  rw [ofReal_integral_norm_eq_lintegral_enorm (i.sub hh.int)]
  rwa [eLpNorm_one_eq_lintegral_enorm (i.sub hh.int).aestronglyMeasurable] at e

lemma positive_test (R : ℝ) :
    ∃ (p : ℝ → ℂ) (P : ℝ → ℝ), Test p ∧ (∀ t, 𝓕 p t = P t) ∧
      (∀ t, 0 ≤ P t) ∧ ∀ t, |t| ≤ R → 1/2 ≤ P t := by
  obtain ⟨g, hg, ho, _, hv⟩ := exists_mollifier
  have m : ({t | 1/2 < ‖g t‖ ^ 2}) ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_const (hg.norm.pow 2)).mem_nhds (by simp [ho]; norm_num)
  obtain ⟨ε, hε, c⟩ := Metric.mem_nhds_iff.mp m
  obtain ⟨r, h₁, h₂⟩ := exists_gt (max 1 (R/ε)) |>.imp fun _ hr ↦ max_lt_iff.mp hr
  obtain ⟨h, hh, _, eq⟩ := hv r h₁.le
  refine ⟨square h, fun t ↦ ‖𝓕 h t‖ ^ 2, hh.square, hh.fourier_square, fun _ ↦ sq_nonneg _, ?_⟩
  intro t ht
  rw [eq]
  apply le_of_lt
  apply c (a := t/r)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos (show 0 < r by linarith),
    div_lt_iff₀ (by linarith), mul_comm ε]
  exact ht.trans_lt ((div_lt_iff₀ hε).mp h₂)

private lemma raise {p q : ℝ → ℂ} (hp : Test p) (hq : Test q) (c : ℂ) :
    ∃ h, Test h ∧ ∀ t, 𝓕 h t = 𝓕 p t * (𝓕 q t + c) := by
  let k := conv p q
  let f := fun x ↦ -c • p x
  have hk := hp.conv hq
  have hf : Test f := ⟨(show ContDiff ℝ ∞ (fun _ : ℝ ↦ -c) from contDiff_const).smul hp.smooth,
    HasCompactSupport.of_support_subset_isCompact hp.compact (fun t ht ↦
      subset_tsupport p (fun e ↦ ht (by simp [f, e])))⟩
  refine ⟨k-f, ⟨hk.smooth.sub hf.smooth, hk.compact.sub hf.compact⟩, ?_⟩
  intro t
  rw [show k-f = fun x ↦ conv p q x - f x from rfl, fourier_sub hk.int hf.int,
    fourier_conv hp.int hq.int]
  unfold f
  rw [fourier_const_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma Test.area {p : ℝ → ℂ} (hp : Test p) : ∫ t, (𝓕 p t).re = (p 0).re := by
  apply (integral_re hp.int_fourier).trans
  apply congrArg Complex.re
  simpa using hp.invert 0

/-- Majorize by the real part of a test transform without inflating the integral much.
First divide by a fixed nonnegative test transform strictly positive on the support.
Approximate uniformly by a test transform, raise by error, then multiply back. -/
lemma majorant {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (hε : 0 < ε) :
    ∃ h, Test h ∧ (∀ t, g t ≤ (𝓕 h t).re) ∧ (h 0).re ≤ (∫ t, g t) + ε := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨p, P, hp, eq, z, high⟩ := positive_test R
  have req : P = fun t ↦ (𝓕 p t).re := funext fun t ↦ by rw [eq]; rfl
  have Pc : Continuous P := req ▸ Complex.continuous_re.comp (continuous_fourier hp.int)
  let f (t) := g t / max (1/2) (P t)
  have nz (t) : 0 < max (1/2) (P t) := lt_of_lt_of_le (by simp) (le_max_left ..)
  have g_eq (t) : g t = P t * f t := by
    by_cases h : g t = 0
    · simp [f, h]
    have ht : |t| ≤ R := by simpa using hR (subset_tsupport g h)
    unfold f
    rw [max_eq_right (high t ht)]
    field_simp [show P t ≠ 0 by linarith [high t ht]]
  have fc : Continuous f := hc.div (continuous_const.max Pc) (fun _ ↦ (nz _).ne')
  have fs : HasCompactSupport (fun t ↦ (f t : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro t ht
    apply subset_tsupport g
    intro e
    apply ht
    simp [f, e]
  obtain ⟨δ, d, da⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ * (p 0).re < ε := by
    have u : IsOpen {x : ℝ | 2 * x * (p 0).re < ε} := isOpen_lt (by fun_prop) continuous_const
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (u.mem_nhds (by simp [hε])))
  obtain ⟨q, hq, a⟩ := uniform_approx (Complex.continuous_ofReal.comp fc) fs d
  obtain ⟨h, hh, e⟩ := raise hp hq δ
  have b (t) : g t ≤ (𝓕 h t).re ∧ (𝓕 h t).re ≤ g t + 2 * δ * P t := by
    have k := abs_le.mp ((Complex.abs_re_le_norm _).trans (a t))
    rw [g_eq, e, eq]
    simp at k ⊢
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith) (z t)
    rw [mul_comm (2*δ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (z t)
  refine ⟨h, hh, fun t ↦ (b t).1, ?_⟩
  have gi : Integrable g := hc.integrable_of_hasCompactSupport hs
  have pi : Integrable (fun t ↦ 2 * δ * P t) := by rw [req]; exact hp.int_fourier.re.const_mul _
  rw [← hh.area]
  apply (integral_mono hh.int_fourier.re (gi.add pi) (fun t ↦ (b t).2)).trans
  simp only [Pi.add_apply]
  rw [integral_add gi pi, integral_const_mul, req, hp.area]
  exact add_le_add le_rfl da.le

variable {a b c d : ℝ}

private lemma cushion (h₁ : c < a) (h₂ : b < d) (h : c ≤ d) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ t, (Icc a b).indicator (fun _ ↦ 1) t ≤ g t) ∧
      (∀ t, g t ≤ (Ioo c d).indicator (fun _ ↦ 1) t) ∧
      b-a ≤ (∫ t, g t) ∧ (∫ t, g t) ≤ d-c := by
  obtain ⟨f, l, r, k, hf⟩ := exists_continuous_one_zero_of_isCompact isCompact_Icc
    isOpen_Ioo.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (Icc_subset_Ioo h₁ h₂))
  have i : Integrable (fun t ↦ f t) := f.continuous.integrable_of_hasCompactSupport k
  have hl (t) : (Icc a b).indicator (fun _ ↦ 1) t ≤ f t := by
    by_cases q : t ∈ Icc a b
    · rw [indicator_of_mem q]; exact (l q).ge
    · rw [indicator_of_notMem q]; exact (hf t).1
  have hr (t) : f t ≤ (Ioo c d).indicator (fun _ ↦ 1) t := by
    by_cases q : t ∈ Ioo c d
    · rw [indicator_of_mem q]; exact (hf t).2
    · rw [indicator_of_notMem q]; exact (r q).le
  refine ⟨_, f.continuous, k, hl, hr, ?_, ?_⟩
  · refine le_trans ?_ (integral_mono ?_ i hl)
    · simp [integral_indicator, Measure.real, ENNReal.toReal_ofReal']
    · rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
  · refine (integral_mono i ?_ hr).trans ?_
    · rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    · simp [integral_indicator, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma majorant_Icc (h : a ≤ b) (hε : 0 < ε) :
    ∃ p, Test p ∧ (∀ t, (Icc a b).indicator (fun _ ↦ 1) t ≤ (𝓕 p t).re) ∧
      (p 0).re ≤ b-a + ε := by
  obtain ⟨g, c, k, l, _, _, j⟩ := cushion (a:=a) (b:=b) (c:=a-ε/4) (d:=b+ε/4)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨p, hp, e, j'⟩ := majorant c k (half_pos hε)
  exact ⟨p, hp, fun t ↦ (l t).trans (e t), by linarith⟩

lemma majorant_neg_Ioo (h : a ≤ b) (hε : 0 < ε) :
    ∃ p, Test p ∧ (∀ t, -(Ioo a b).indicator (fun _ ↦ 1) t ≤ (𝓕 p t).re) ∧
      (p 0).re ≤ a-b + ε := by
  obtain ⟨g, c, k, _, l, j, _⟩ := cushion (a:=a+ε/4) (b:=b-ε/4) (by linarith) (by linarith) h
  obtain ⟨p, hp, e, j'⟩ := majorant (g := fun t ↦ -g t) c.neg k.neg (half_pos hε)
  rw [integral_neg] at j'
  exact ⟨p, hp, fun t ↦ (neg_le_neg (l t)).trans (e t), by linarith⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling
