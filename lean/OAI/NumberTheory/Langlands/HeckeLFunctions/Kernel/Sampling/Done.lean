module

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.API
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Upper

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : ℝ}
variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

/-!
A substitute for the entire-function zeros argument of the manuscript: there is
a uniformly bounded interval covering the exceptional weights. Insert artificial
zeros on a fine net there using a product of finitely many low-band trig factors;
adapt the frequency so the value at the target point is 1.
-/

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n*x) = e x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_mul, ih, pow_succ]

lemma e_small {a : ℝ} (ha : 0 < a) : ∃ c : ℝ, |c| ≤ a ∧ e c ≠ 1 := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp Real.fourierChar_ne_one
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|/a)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine ⟨x/n, ?_, fun he => hx (Subtype.ext ?_)⟩
  · rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm]
    exact ((div_lt_iff₀ ha).mp hn).le
  · change e x = 1
    rw [show x = n*(x/n) by field_simp, e_nat_mul, he, one_pow]

lemma insert_one {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t b : ℝ) {T : ℝ} {f : ℝ → E}, Band T f →
      ∃ g, Band (T+r) g ∧ g t = f t ∧ (∀ u, ‖g u‖ ≤ C * ‖f u‖) ∧
        (∃ z, |z-b| ≤ δ ∧ g z = 0) := by
  obtain ⟨c,hc,hne⟩ := e_small (mul_pos hr hδ)
  let d := (e c - 1)⁻¹
  refine ⟨‖d‖₊ * 2, ?_⟩
  intro E _ _ t b T f hf
  obtain ⟨z,hb,hz⟩ : ∃ z, |z-b| ≤ δ ∧ δ ≤ |t-z| := by
    rcases le_total t b with h|h
    · exact ⟨b+δ, by rw [add_sub_cancel_left, abs_of_pos hδ],
        le_trans (by linarith) (neg_le_abs _)⟩
    · exact ⟨b-δ, by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hδ],
        le_trans (by linarith) (le_abs_self _)⟩
  let q := c/(t-z)
  have hp := hδ.trans_le hz
  have hq : |q| ≤ r := by
    rw [abs_div, div_le_iff₀ hp]
    exact hc.trans (mul_le_mul_of_nonneg_left hz hr.le)
  let g u := d • (e (-(q*z)) • e (q*u) • f u - f u)
  have heq u : g u = (d * (e (q*(u-z)) - 1)) • f u := by
    rw [mul_sub q, sub_eq_add_neg _ (q*z), add_comm (q*u), e_add, mul_smul, sub_smul, one_smul, mul_smul]
  refine ⟨g, ?_, ?_, ?_, z, hb, by simp [heq]⟩
  · exact ((((hf.modulate q).mono (by linarith)).const_smul _).sub
      (hf.mono (by linarith))).const_smul _
  · rw [heq, show q*(t-z) = c by exact div_mul_cancel₀ c (abs_pos.mp hp),
      inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  · intro u
    rw [heq, norm_smul, norm_mul, NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
    gcongr
    exact (norm_sub_le _ _).trans (by simp; norm_num)

lemma insert_many {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (s : Finset ℝ) :
    ∃ C : ℝ≥0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t b : ℝ) {T : ℝ} {f : ℝ → E}, Band T f →
      ∃ g, Band (T+r) g ∧ g t = f t ∧ (∀ u, ‖g u‖ ≤ C * ‖f u‖) ∧
        ∀ x ∈ s, ∃ z, |z-(x+b)| ≤ δ ∧ g z = 0 := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨1, ?_⟩
    intro E _ _ t b T f hf
    exact ⟨f,hf.mono (by linarith),rfl,by simp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨C,hC⟩ := ih (half_pos hr)
    obtain ⟨D,hD⟩ := insert_one hδ (half_pos hr)
    refine ⟨D*C, ?_⟩
    intro E _ _ t b T f hf
    obtain ⟨g,hg,hgt,hgb,hgz⟩ := hC t b hf
    obtain ⟨k,hk,hkt,hkb,hkz⟩ := hD t (a+b) hg
    refine ⟨k,hk.mono (by linarith), hkt.trans hgt, fun u => ?_, fun x hx => ?_⟩
    · rw [NNReal.coe_mul, mul_assoc]
      exact (hkb u).trans (mul_le_mul_of_nonneg_left (hgb u) D.coe_nonneg)
    · rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hkz
      · obtain ⟨z,hz,h0⟩ := hgz x hx
        exact ⟨z,hz,by simpa [h0] using hkb z⟩

lemma Moderate.insert_bad (hw : Moderate w) (M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : ι) (t : ℝ) {T : ℝ} {f : ℝ → E}, Band T f →
      ∃ g, Band (T+1) g ∧ g t = f t ∧ (∀ u, ‖g u‖ ≤ C * ‖f u‖) ∧
        ∀ y, w i y ≤ M → ∃ z, |z-y| < δ ∧ g z = 0 := by
  obtain ⟨R,hR⟩ := hw.diameter M
  obtain ⟨s,hs⟩ := (isCompact_Icc (a := -R) (b := R)).elim_finite_subcover
    (fun x => Metric.ball x (δ/2)) (fun x => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hδ)⟩)
  obtain ⟨C,hC⟩ := insert_many (half_pos hδ) zero_lt_one s
  refine ⟨C,?_⟩
  intro E _ _ i t T f hf
  obtain ⟨b,hb⟩ : ∃ b, ∀ y, w i y ≤ M → |y-b| ≤ R := by
    by_cases h : ∃ b, w i b ≤ M
    · obtain ⟨b,hb⟩ := h
      exact ⟨b, fun y hy => hR i y b hy hb⟩
    · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨g,hg,hgt,hgb,hgz⟩ := hC t b hf
  refine ⟨g,hg,hgt,hgb, fun y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs (abs_le.mp (hb y hy)))
  rw [Metric.mem_ball, Real.dist_eq] at hxy
  obtain ⟨z,hz,h0⟩ := hgz x hx
  refine ⟨z,?_,h0⟩
  rw [show z-y = (z-(x+b)) - (y-b-x) by ring]
  exact (abs_sub _ _).trans_lt ((add_lt_add_of_le_of_lt hz hxy).trans_eq (add_halves δ))

lemma Weak.sup (hw : Moderate w) (hv : Weak w ν) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (i : ι) (t : ℝ) {f : ℝ → E}, Band T f →
      ‖f t‖ₑ ≤ C * ∫⁻ u, iw (w i) u * ‖f u‖ₑ ∂(ν i) := by
  obtain ⟨δ,hδ,hslow⟩ := slow (T+1)
  obtain ⟨M,C,hC⟩ := hv.box_iw hw hδ
  obtain ⟨D,hD⟩ := hw.insert_bad M hδ
  refine ⟨C*(4*D),?_⟩
  intro E _ _ _ i t f hf
  obtain ⟨g,hg,hgt,hgb,hgz⟩ := hD i t hf
  by_cases ht : f t = 0
  · simp [ht]
  let B := ⨆ u, ‖g u‖
  have hb : ∀ u, ‖g u‖ ≤ B := le_ciSup hg.bdd
  have hbt : ‖f t‖ ≤ B := hgt ▸ hb t
  have hpos := (norm_pos_iff.mpr ht).trans_le hbt
  obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup (show B/2 < B by linarith)
  have hl (u : ℝ) (hu : |u-y| < δ) : B < 4 * ‖g u‖ := by
    have := hslow hg B hb y u hu
    have := (abs_le.mp (abs_norm_sub_norm_le (g u) (g y))).1
    linarith

  have hM : M ≤ w i y := by
    by_contra! h
    obtain ⟨z,hz,h0⟩ := hgz y h.le
    have hv := hl z hz
    rw [h0,norm_zero,mul_zero] at hv
    exact hpos.not_gt hv
  refine le_trans (le_mul_of_one_le_left' (hC i y hM)) ?_
  rw [ENNReal.coe_mul, mul_assoc, mul_assoc]
  gcongr 1
  rw [← lintegral_mul_const' _ _ (by finiteness),
      ← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.ball y δ) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  rw [mul_left_comm (↑(4*D : ℝ≥0) : ℝ≥0∞)]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  exact hbt.trans ((hl u hu).le.trans (by gcongr; apply hgb))

lemma Weak.lower (hw : Moderate w) (hv : Weak w ν) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E},
      Band T f → weightNorm (w i) f ≤ C * ∫⁻ u, ‖f u‖ₑ ∂(ν i) := by
  obtain ⟨C,hC⟩ := hv.sup hw (1+T)
  obtain ⟨a,ha,hs,hi⟩ := exists_unit
  have ha0 : 𝓕 a 0 = 1 := by simpa [fourier_eq] using hi
  have hm : Integrable (fun u => (1+‖u‖) * ‖𝓕 a (-u)‖) := by
    simpa using ha.moment.comp_neg
  obtain ⟨D,hD⟩ := hw.K_bound hm
  refine ⟨D*C,?_⟩
  intro i E _ _ _ f hf
  have := hv.locally i
  let H (u) := C * (iw (w i) u * ‖f u‖ₑ)
  have hw' := (hw.meas i).coe_nnreal_ennreal
  have hmH : Measurable H :=
    measurable_const.mul (hw'.inv.mul hf.cont.enorm.measurable)
  refine le_trans (kernel_bound (ν := ν i)
    ((continuous_fourier ha.int).comp continuous_neg).enorm.measurable hmH hw' hw' (hD i) ?_) ?_

  · intro t
    have hb : Band 1 (𝓕 a) := ⟨_,ha.cont,hs,rfl⟩
    have h := hC i t ((hb.translate t).smul hf)
    rw [sub_self, ha0, one_smul] at h
    refine h.trans ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono (fun u => ?_)
    rw [Function.comp_apply, neg_sub, enorm_smul]
    unfold H
    exact le_of_eq (by ring)
  · rw [ENNReal.coe_mul, mul_assoc, ← lintegral_const_mul' (C:ℝ≥0∞) _ (by finiteness)]
    gcongr 1
    refine lintegral_mono (fun u => ?_)
    unfold H
    rw [mul_left_comm, ← mul_assoc _ _ ‖f u‖ₑ, hw.cancel, one_mul]

public theorem theorem_proof (ι : Type*) : Theorem ι :=
  fun _ _ hw hv => ⟨hv.upper hw, hv.lower hw, fun T => hw.mul T⟩
