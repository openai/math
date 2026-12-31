module

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Band
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : ℝ}
variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

section
variable {h g : ℝ → ℂ}

lemma Test.conv (hh : Test h) (hg : Test g) : Test (Sampling.conv h g) where
  smooth := hg.compact.contDiff_convolution_right (μ := volume) (ContinuousLinearMap.mul ℝ ℂ)
    hh.cont.locallyIntegrable hg.smooth
  compact := hh.compact.convolution _ hg.compact

def star (h : ℝ → ℂ) : ℝ → ℂ := fun x => conj (h (-x))

lemma Test.star (hh : Test h) : Test (Sampling.star h) where
  smooth := Complex.conjCLE.contDiff.comp (hh.smooth.comp contDiff_id.neg)
  compact := (hh.compact.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)

lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  apply mul_right_cancel₀ (show e x ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← e_add, neg_add_cancel, e_zero, Complex.conj_mul', norm_e]
  simp

lemma fourier_star (h : ℝ → ℂ) (t : ℝ) : 𝓕 (star h) t = conj (𝓕 h t) := by
  simp only [fourier_eq, star, smul_eq_mul]
  rw [← integral_neg_eq_self, ← integral_conj]
  simp [← e_neg]

def square (h : ℝ → ℂ) := conv h (star h)

lemma Test.square (hh : Test h) : Test (Sampling.square h) := hh.conv hh.star

lemma Test.fourier_square (hh : Test h) (t : ℝ) :
    𝓕 (Sampling.square h) t = ↑(‖𝓕 h t‖ ^ 2 : ℝ) := by
  rw [Sampling.square, fourier_conv hh.int hh.star.int, fourier_star,
    smul_eq_mul, Complex.mul_conj', Complex.ofReal_pow]


lemma Weak.square_bound (hw : Moderate w) (hv : Weak w ν) (hh : Test h) :
    ∃ C : ℝ≥0, ∀ i t, (∫⁻ u, ‖𝓕 h (u-t)‖ₑ ^ 2 ∂(ν i)) ≤ C * (w i t : ℝ≥0∞) := by
  obtain ⟨C,hC⟩ := hv.asympt hh.square.smooth hh.square.compact
  refine ⟨C.toNNReal + ‖square h 0‖₊, fun i t => ?_⟩
  let I := ∫ u, 𝓕 (square h) (u-t) ∂(ν i)
  calc
    _ = ENNReal.ofReal I.re := by
      have hi := hv.int hh.square.smooth hh.square.compact i t
      unfold I
      rw [← RCLike.re_to_complex]
      erw [← integral_re hi, ofReal_integral_eq_lintegral_ofReal hi.re]
      · simp_rw [hh.fourier_square, RCLike.re_to_complex, Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
      · refine .of_forall fun u => ?_
        simp only [Pi.zero_apply, hh.fourier_square, RCLike.re_to_complex, Complex.ofReal_re]
        positivity
    _ ≤ _ := by
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      refine (Complex.re_le_norm _).trans ?_
      have : ‖I‖ ≤ C + ↑(w i t) * ‖square h 0‖ := by
        have hbound := norm_le_insert' I ((w i t : ℂ) * square h 0)
        have hbound' := hbound.trans (add_le_add_right (hC i t) _)
        rw [add_comm C]
        simpa using hbound'
      have hw' : (1:ℝ) ≤ w i t := hw.one_le i t
      rw [NNReal.coe_mul, NNReal.coe_add, coe_nnnorm, add_mul, mul_comm ‖_‖]
      exact this.trans (add_le_add_left ((Real.le_coe_toNNReal _).trans
        (le_mul_of_one_le_right (NNReal.coe_nonneg _) hw')) _)

lemma Weak.upper_kernel (hw : Moderate w) (hv : Weak w ν) (T : ℝ) :
    ∃ g, Test g ∧ (∀ x, |x| ≤ T → g x = 1) ∧
    ∃ C : ℝ≥0, ∀ i t, (∫⁻ u, ‖𝓕 g (u-t)‖ₑ ∂(ν i)) ≤ C * (w i t : ℝ≥0∞) := by
  obtain ⟨a,ha,hs,hi⟩ := exists_unit
  obtain ⟨b,hb,h1⟩ := exists_flat (T+1)
  refine ⟨_, ha.conv hb, fun x hx => ?_, ?_⟩
  · rw [conv_eq, ← hi]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_or_gt |y| 1 with hy|hy
    · rw [h1 _ ((abs_sub x y).trans (add_le_add hx hy)), smul_eq_mul, mul_one]
    · rw [hs y hy, zero_smul]
  · obtain ⟨A,hA⟩ := hv.square_bound hw ha
    obtain ⟨B,hB⟩ := hv.square_bound hw hb
    refine ⟨A+B, fun i t => ?_⟩
    rw [ENNReal.coe_add, add_mul]
    refine le_trans ?_ (add_le_add (hA i t) (hB i t))
    rw [← lintegral_add_left]
    · refine lintegral_mono (fun u => ?_)
      rw [fourier_conv ha.int hb.int, enorm_smul]
      rcases le_total ‖𝓕 a (u-t)‖ₑ ‖𝓕 b (u-t)‖ₑ with h|h

      · apply le_add_left; rw [sq]; gcongr
      · apply le_add_right; rw [sq]; gcongr
    · have := (continuous_fourier ha.int).measurable
      fun_prop

lemma Weak.upper (hw : Moderate w) (hv : Weak w ν) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E},
      Band T f → (∫⁻ u, ‖f u‖ₑ ∂(ν i)) ≤ C * weightNorm (w i) f := by
  obtain ⟨g,hg,h1,C,hC⟩ := hv.upper_kernel hw T
  refine ⟨C, ?_⟩
  intro i E _ _ _ f hf
  have := hv.locally i
  have h := kernel_bound (μ := ν i) (ν := volume) (C := C) (b := fun _ => 1)
    (G := fun t => ‖f t‖ₑ)
    (continuous_fourier hg.int).enorm.measurable hf.cont.enorm.measurable
    (hw.meas i).coe_nnreal_ennreal measurable_const
  simp only [one_mul] at h
  apply h (hC i)
  intro t
  rw [hf.reproduce hg h1 t]
  simpa only [enorm_smul] using enorm_integral_le_lintegral_enorm
    (μ := volume) (fun u => 𝓕 g (t-u) • f u)

end

open Metric
open scoped Real

lemma square_zero_pos {h} (hh : Test h) (hne : h 0 ≠ 0) : 0 < (square h 0).re := by
  have heq : square h 0 = ↑(∫ x, ‖h x‖ ^ 2) := by
    simp [square, conv_eq, star, Complex.mul_conj', ← integral_complex_ofReal]
  rw [heq, Complex.ofReal_re]
  apply integral_pos_of_integrable_nonneg_nonzero (hh.cont.norm.pow 2) _ (fun x => sq_nonneg _) (x := 0)
  · simpa using hne
  · simpa [pow_two] using (hh.cont.norm.mul hh.cont.norm).integrable_of_hasCompactSupport
      (μ := volume) (hh.compact.norm.mul_right)

private lemma alg {A t : ℝ} (h : |A|+1 ≤ |t|) (z : ℂ) :
    ((A:ℂ) • (↑(‖z‖^2) : ℂ) - ↑(‖(2*(π:ℂ)*Complex.I*(t:ℂ)) • z‖ ^ 2)).re ≤ 0 := by
    rw [norm_smul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_eq_abs, mul_pow (_*|t|), smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.ofReal_re, sub_nonpos]
    norm_num
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : |A|+1 ≤ 2*π*|t| :=
      h.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))
    nlinarith [le_abs_self A, abs_nonneg A]

lemma minorant_aux :
    ∃ h, Test h ∧ 0 < (h 0).re ∧
      ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ |t| → (𝓕 h t).re ≤ 0 := by
  obtain ⟨g,hg,h1⟩ := exists_flat 0
  obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  have hk : Test (deriv g) := ⟨hd', hg.compact.deriv⟩
  obtain ⟨A,hA⟩ : ∃ A : ℝ, (square (deriv g) 0).re < A * (square g 0).re := by
    have hp := square_zero_pos hg (by rw [h1 0 (by simp)]; simp)
    obtain ⟨A,hA⟩ := exists_gt ((square (deriv g) 0).re / (square g 0).re)
    exact ⟨A,(div_lt_iff₀ hp).mp hA⟩

  have ht : Test (fun x => (A:ℂ) • square g x) :=
    ⟨hg.square.smooth.const_smul _, hg.square.compact.comp_left (g := fun x => (A:ℂ) • x) (smul_zero _)⟩
  refine ⟨_, ⟨ht.smooth.sub hk.square.smooth, ht.compact.sub hk.square.compact⟩, ?_,
    |A|+1, by positivity, fun t h => ?_⟩
  · simpa using hA
  · rw [fourier_sub ht.int hk.square.int, fourier_const_smul, hg.fourier_square,
      hk.fourier_square, Real.fourier_deriv hg.int hd hk.int]
    exact alg h _

lemma fourier_dilate (g : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (fun x => g (c*x)) t = c⁻¹ • 𝓕 g (t/c) := by
  have h := Measure.integral_comp_mul_left (fun x => e (-(x*(t/c))) • g x) c
  simp_rw [show ∀ x, c*x*(t/c) = x*t by intro;field_simp] at h
  simpa [fourier_eq, abs_of_pos hc] using h

lemma minorant {δ : ℝ} (hδ : 0 < δ) :
    ∃ h, Test h ∧ 0 < (h 0).re ∧ ∀ t, δ ≤ |t| → (𝓕 h t).re ≤ 0 := by
  obtain ⟨g,hg,h0,R,hR,h⟩ := minorant_aux
  let c := δ/R
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun x => g (c*x),
    ⟨hg.smooth.comp (by fun_prop), hg.compact.comp_homeomorph (Homeomorph.mulLeft₀ _ hc.ne')⟩,
    by simpa, fun t ht => ?_⟩
  rw [fourier_dilate _ hc, Complex.real_smul, Complex.re_ofReal_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply h
  rw [abs_div, abs_of_pos hc, le_div_iff₀ hc, show R*c = δ by unfold c; field_simp]
  exact ht

lemma Weak.box (hv : Weak w ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M C : ℝ≥0, ∀ i t, M ≤ w i t →
      (w i t : ℝ≥0∞) ≤ C * ν i (ball t δ) := by
  obtain ⟨h,hh,h0,hneg⟩ := minorant hδ
  obtain ⟨B,hB⟩ := hv.asympt hh.smooth hh.compact
  let a := (h 0).re/2
  let D := ∫ x, ‖h x‖
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(B/a).toNNReal, (D/a).toNNReal, fun i t ht => ?_⟩
  have hi := hv.int hh.smooth hh.compact i t
  have hl : (w i t : ℝ) * a ≤ ∫ u, RCLike.re (𝓕 h (u-t)) ∂(ν i) := by
    rw [integral_re hi, RCLike.re_to_complex]
    have hb : B ≤ (w i t : ℝ) * a := (div_le_iff₀ ha).mp
      ((Real.le_coe_toNNReal _).trans ht)
    have hv' := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hB i t))
    rw [Complex.sub_re, Complex.re_ofReal_mul] at hv'
    unfold a at *
    linarith
  have := hv.locally i
  have hf : ν i (ball t δ) ≠ ⊤ := measure_ball_lt_top.ne
  have hu := integral_mono hi.re
    (show Integrable ((ball t δ).indicator (fun _ => D)) (ν i)
      from (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hf))
    (fun u => by
      simp only [RCLike.re_to_complex]
      by_cases hu : u ∈ ball t δ
      · rw [indicator_of_mem hu]
        exact (Complex.re_le_norm _).trans (norm_fourier_le _ _)
      · rw [indicator_of_notMem hu]
        apply hneg
        simpa [Real.dist_eq] using hu)
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at hu
  have he : (w i t : ℝ) ≤ (D/a) * (ν i).real (ball t δ) := by
    rw [mul_comm, ← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr (hl.trans hu)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul' (measureReal_nonneg), ofReal_measureReal hf]
  exact le_rfl

def iw (w : ℝ → ℝ≥0) (t : ℝ) : ℝ≥0∞ := (w t : ℝ≥0∞)⁻¹

lemma Moderate.cancel (hw : Moderate w) (i : ι) (t : ℝ) :
    (w i t : ℝ≥0∞) * iw (w i) t = 1 := by
  have h : 0 < w i t := zero_lt_one.trans_le (hw.one_le i t)
  exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

lemma Weak.box_iw (hw : Moderate w) (hv : Weak w ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M C : ℝ≥0, ∀ i t, M ≤ w i t →
      1 ≤ C * ∫⁻ u in ball t δ, iw (w i) u ∂(ν i) := by
  obtain ⟨M,C,hC⟩ := hv.box hδ
  obtain ⟨B,hB⟩ := hw.growth
  let D := B * (1 + δ.toNNReal)
  refine ⟨M,C*D, fun i t ht => ?_⟩
  have he : ν i (ball t δ) ≤ (D * (w i t : ℝ≥0∞)) *
      ∫⁻ u in ball t δ, iw (w i) u ∂(ν i) := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    have heq : ν i (ball t δ) = ∫⁻ _ in ball t δ, 1 ∂(ν i) := by simp
    rw [heq]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [← hw.cancel i u, ← ENNReal.coe_mul]
    gcongr
    apply (hB i u t).trans

    unfold D
    gcongr
    rw [mem_ball, dist_eq_norm_sub] at hu
    exact NNReal.coe_le_coe.mp (hu.le.trans (Real.le_coe_toNNReal _))
  rw [← hw.cancel i t]
  refine (mul_le_mul_left ((hC i t ht).trans (mul_le_mul_right he _)) _).trans ?_
  rw [ENNReal.coe_mul C D]
  conv_rhs => rw [← one_mul ((C:ℝ≥0∞) * D), ← hw.cancel i t]
  exact le_of_eq (by ring)
