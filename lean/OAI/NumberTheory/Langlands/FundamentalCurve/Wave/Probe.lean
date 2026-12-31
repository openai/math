module

public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Langlands.LaplaceConvolution
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Probe for counting irreducibles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open Filter MeasureTheory
open scoped ContDiff Topology

structure Probe where
  φ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  nonneg (x : ℝ) : 0 ≤ (φ x).re
  real (x : ℝ) : (φ x).im = 0
  pos : ∃ x : ℝ, 0 < (φ x).re
  fourier (t : ℝ) : angFT φ t = ↑‖angFT φ t‖

namespace Probe

variable (b : Probe)

def shift (R : ℝ) (x : ℝ) := b.φ (x - R)

@[simp] lemma shift_zero : b.shift 0 = b.φ := by ext x : 1; simp [shift]

def pole (R : ℝ) : ℝ :=
  (laplace (b.shift R) (1 / 2) + laplace (b.shift R) (-1 / 2)).re

lemma shift_smooth (R : ℝ) : ContDiff ℝ ∞ (b.shift R) :=
  b.smooth.comp (contDiff_id.sub contDiff_const)

lemma shift_compact (R : ℝ) : HasCompactSupport (b.shift R) :=
  b.compact.comp_homeomorph (.subRight R)

lemma norm_angFT_shift (R t : ℝ) : ‖angFT (b.shift R) t‖ = ‖angFT b.φ t‖ := by
  unfold shift
  rw [angFT_comp_sub_right, norm_smul]
  simp [Complex.norm_exp]

lemma integral_shift_le (μ : Measure ℝ) (R : ℝ) :
    ‖∫ t, angFT (b.shift R) t ∂μ‖ ≤ (∫ t, angFT b.φ t ∂μ).re := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [b.norm_angFT_shift]
  exact (congrArg Complex.re ((integral_complex_ofReal ..).symm.trans
    (integral_congr_ae (.of_forall fun t => (b.fourier t).symm))))

lemma laplace_pos (a : ℝ) : 0 < (laplace b.φ a).re := by
  let f (x : ℝ) := Real.exp (a * x) * (b.φ x).re
  have e : laplace b.φ a = ↑(∫ x, f x) := by
    rw [laplace_eq_integral, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hx : ((b.φ x).re : ℂ) = b.φ x := Complex.ext rfl (b.real x).symm
    simp [f, hx]
  rw [e, Complex.ofReal_re]
  have hc : Continuous f := by
    have := b.smooth.continuous
    fun_prop
  obtain ⟨x, hx⟩ := b.pos
  refine integral_pos_of_integrable_nonneg_nonzero (x := x) hc
    (hc.integrable_of_hasCompactSupport ?_) (fun y => mul_nonneg
      (Real.exp_pos _).le (b.nonneg y)) (mul_pos (Real.exp_pos _) hx).ne'
  exact (b.compact.comp_left (g := Complex.re) rfl).mul_left

lemma pole_atTop : Tendsto b.pole atTop atTop := by
  have ht : Tendsto (fun R : ℝ => Real.exp ((1/2) * R)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ (ht.atTop_mul_const (b.laplace_pos (1/2)))
  refine .of_forall fun R => ?_
  have e (a : ℝ) : (laplace (b.shift R) a).re =
      Real.exp (a * R) * (laplace b.φ a).re := by
    unfold shift
    rw [laplace_comp_sub_right, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    rw [smul_eq_mul, Complex.re_ofReal_mul]
  unfold pole
  rw [Complex.add_re, show (1/2:ℂ) = ↑(1/2:ℝ) by norm_num,
    show (-1/2:ℂ) = ↑(-1/2:ℝ) by norm_num, e, e]
  exact le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (b.laplace_pos _)).le

end Probe

open Complex in
open scoped ComplexConjugate in
-- As in OAI.Analysis.Langlands.TransformMajorant.
instance : Nonempty Probe := by
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : ℝ)) := ⟨⟨1, 2, by norm_num, by norm_num⟩⟩
  let f : ℝ → ℂ := fun x => b x
  have hd : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport f := b.hasCompactSupport.comp_left (g := ofReal) (by simp)
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  let φ := convolution f f (ContinuousLinearMap.mul ℂ ℂ) volume
  have e (x) : φ x = ↑(∫ y, b y * b (x - y)) := by
    rw [← integral_complex_ofReal]
    change ∫ y, (b y : ℂ) * b (x-y) = _
    exact integral_congr_ae (.of_forall fun y => (ofReal_mul ..).symm)
  refine ⟨⟨φ, hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    hi.locallyIntegrable hd, hc.convolution _ hc, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [e, ofReal_re]
    exact integral_nonneg fun y => mul_nonneg b.nonneg b.nonneg
  · simp [e]
  · refine ⟨0, ?_⟩
    rw [e, ofReal_re]
    simp only [zero_sub, ContDiffBump.neg]
    have ct : Continuous (fun y => b y * b y) := b.continuous.mul b.continuous
    exact integral_pos_of_integrable_nonneg_nonzero (x := 0) ct
      (ct.integrable_of_hasCompactSupport b.hasCompactSupport.mul_left)
      (fun _ => mul_self_nonneg _) (by simp [b.eventuallyEq_one.eq_of_nhds])
  · intro t
    have hg : conj (angFT f t) = angFT f t := by
      simpa only [f, conj_ofReal, ← angFT_comp_neg, ContDiffBump.neg] using
        (angFT_conj f t).symm
    have ht : angFT φ t = (‖angFT f t‖ : ℂ)^2 := by
      rw [← mul_conj', hg]
      exact angFT_mul_convolution hi hi t
    rw [ht]
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
