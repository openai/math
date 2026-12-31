module

public import OAI.NumberTheory.Langlands.HadamardAPI
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating the Hadamard expansion on a vertical line

Exchange is justified by absolute convergence from order one. The regularized kernel
`1/(s-z)-1/(w-z)`, integrated against a weight function with quadratic decay on a line
well away from `z`, gives decay like `⟨z⟩^(-5/4)` even with absolute values inside.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

open Complex MeasureTheory Set

private lemma decay_aux {D P R T C : ℝ} (hD : 0 < D) (hT : 0 < T) (hR : 0 < R)
    (hC : 0 < C) (hP : R ≤ P) (h : D ≤ C * (T * P)) :
    1 / (D * (T * P)) ≤
      D^(-(5/4 : ℝ)) * C^(1/4 : ℝ) * (T^(-(3/2 : ℝ)) + R^(-(3/2 : ℝ))) := by
  have hp := hR.trans_le hP
  calc
    _ = D^(-(5/4 : ℝ)) * (D^(1/4 : ℝ) * (T * P)⁻¹) := by
      rw [← mul_assoc (D^_), ← Real.rpow_add hD,
        show -(5/4) + (1/4 : ℝ) = -1 by norm_num]
      rw [Real.rpow_neg_one, one_div, mul_inv]
    _ ≤ D^(-(5/4 : ℝ)) * ((C * (T * P))^(1/4 : ℝ) * (T * P)⁻¹) := by gcongr
    _ ≤ _ := by
      rw [Real.mul_rpow hC.le (by positivity), mul_assoc (C^_), ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity), Real.mul_rpow hT.le hp.le]
      apply le_trans _ (add_le_add le_rfl
        (Real.rpow_le_rpow_of_nonpos hR hP (by norm_num)))
      rw [show (1/4 + -1 : ℝ) = -(3/4) by norm_num,
        show (-(3/2) : ℝ) = -(3/4) + -(3/4) by norm_num, Real.rpow_add hT,
        Real.rpow_add hp]
      generalize T ^ (-(3/4 : ℝ)) = a, P ^ (-(3/4 : ℝ)) = b
      nlinarith [sq_nonneg (a-b)]

private def weight (t : ℝ) := (1 + |t|)^(-(3/2 : ℝ))

variable {g : ℝ → ℂ}

private lemma kernel_pointwise (a w : ℂ)
    (hd : ∃ C > 0, ∀ t, ‖g t‖ ≤ C * (1 + |t|)^(-(2 : ℝ))) :
    ∃ M : ℝ, ∀ z : ℂ, 1 ≤ ‖w - z‖ → ∀ t : ℝ, 1 ≤ ‖a + I*t - z‖ →
      ‖((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t‖ ≤
        (1 + ‖z‖)^(-(5/4 : ℝ)) * M * (weight t + weight ((a-z).im + t)) := by
  obtain ⟨C, hC, hg⟩ := hd
  let A := 2 + ‖a‖ + ‖w‖
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(A * A * C * 2) * A^(1/4 : ℝ), fun z hw t hs ↦ ?_⟩
  let s := a + I*t
  let T := 1 + |t|
  let D := 1 + ‖z‖
  have hs' := zero_lt_one.trans_le hs
  have hw' := zero_lt_one.trans_le hw
  have ht : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have hs_bd : ‖s‖ ≤ ‖a‖ + |t| := by simpa using norm_add_le a (I*t)
  have h₁ : ‖w - s‖ ≤ A * T := by
    unfold A T
    nlinarith only [hs_bd, abs_nonneg t, norm_sub_le w s, norm_nonneg a, norm_nonneg w]
  have h₂ : D / A ≤ ‖w - z‖ := by
    rw [div_le_iff₀ hA]
    unfold D A
    have : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by simpa using norm_sub_le w (w - z)
    nlinarith only [this, hw, norm_nonneg a, norm_nonneg w]
  have h₃ : 1 + |(a-z).im + t| ≤ 2 * ‖s - z‖ := by
    rw [show (a-z).im + t = (s-z).im by simp [s]; ring]
    linarith [abs_im_le_norm (s-z)]
  have h₄ : D ≤ A * (T * (2 * ‖s - z‖)) := by
    rw [← mul_assoc]
    have H : 1 + ‖s‖ ≤ A * T := by
      unfold A T
      nlinarith only [abs_nonneg t, hs_bd, norm_nonneg a, norm_nonneg w]
    have : ‖z‖ ≤ ‖s‖ + ‖s - z‖ := by simpa using norm_sub_le s (s - z)
    unfold D
    nlinarith only [H, this, hs, norm_nonneg s]
  rw [inv_sub_inv (norm_pos_iff.mp hs') (norm_pos_iff.mp hw'), sub_sub_sub_cancel_right,
    norm_mul, norm_div, norm_mul]
  calc
    _ ≤ A * T / (‖s - z‖ * (D / A)) * (C * T^(-(2 : ℝ))) := by
      gcongr
      exact hg t
    _ = (A * A * C * 2) * (1 / (D * (T * (2 * ‖s - z‖)))) := by
      rw [Real.rpow_neg ht.le, Real.rpow_two]; field_simp
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (decay_aux hD ht (by positivity) hA h₃ h₄) (by positivity)) ?_
      unfold weight D T
      exact le_of_eq (by ring)

lemma kernel_integral_decay (a w : ℂ) (hg : Continuous g)
    (hd : ∃ C > 0, ∀ t, ‖g t‖ ≤ C * (1 + |t|)^(-(2 : ℝ))) :
    ∃ M : ℝ, ∀ z : ℂ, 1 ≤ ‖w - z‖ → (∀ t : ℝ, 1 ≤ ‖a + I*t - z‖) →
      Integrable (fun t : ℝ ↦ ((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t) ∧
        (∫ t : ℝ, ‖((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t‖) ≤
          (1 + ‖z‖)^(-(5/4 : ℝ)) * M := by
  obtain ⟨M, h⟩ := kernel_pointwise a w hd
  have hi : Integrable weight := integrable_one_add_norm (by norm_num)
  refine ⟨M * ((∫ t, weight t) + (∫ t, weight t)), fun z hw hs ↦ ?_⟩
  have hs' (t : ℝ) := norm_pos_iff.mp (zero_lt_one.trans_le (hs t))
  have hc : Continuous (fun t : ℝ ↦ ((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t) := by fun_prop
  have hj := hi.comp_add_left (a-z).im
  have hb := (hi.add hj).const_mul ((1 + ‖z‖)^(-(5/4 : ℝ)) * M)
  have hi' := hb.mono' hc.aestronglyMeasurable (ae_of_all _ fun t ↦ h z hw t (hs t))
  refine ⟨hi', (integral_mono hi'.norm hb fun t ↦ h z hw t (hs t)).trans_eq ?_⟩
  rw [integral_const_mul, integral_add' hi hj, integral_add_left_eq_self, mul_assoc]

variable [Hadamard] {a w : ℂ}

/-- Integrate the partial fraction expansion on a vertical line.

`w` is an arbitrary base point away from the divisor. -/
lemma QuotOrderOne.hasSum_integral_logDeriv_sub {f : MerUnits} (hf : f.QuotOrderOne)
    (ha : ∀ z, f.ord z ≠ 0 → 1 ≤ |a.re - z.re|)
    (hw : ∀ z, f.ord z ≠ 0 → 1 ≤ ‖w - z‖)
    (hg : Continuous g)
    (hd : ∃ C > 0, ∀ t, ‖g t‖ ≤ C * (1 + |t|)^(-(2 : ℝ))) :
    HasSum
      (fun z ↦ f.ord z * (∫ t : ℝ, ((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t))
      (∫ t : ℝ, (logDeriv f (a + I*t) - logDeriv f w) * g t) := by
  let S := Function.support f.ord
  let u (z : ℂ) (t : ℝ) := f.ord z * (((a + I*t - z)⁻¹ - (w - z)⁻¹) * g t)
  have hsum := hf.goodCount (5/4) (by norm_num)
  have hc : S.Countable := hsum.countable_support.mono fun z hz ↦ by
    have : (f.ord z : ℝ) ≠ 0 := by exact_mod_cast (hz : f.ord z ≠ 0)
    exact mul_ne_zero (abs_ne_zero.mpr this) (by positivity)
  have := hc.to_subtype
  have ha' (z : S) (t : ℝ) : 1 ≤ ‖a + I*t - z‖ :=
    (ha z z.prop).trans (by simpa using abs_re_le_norm (a + I*t - z))
  obtain ⟨M, h⟩ := kernel_integral_decay a w hg hd
  have hh (z : S) := h z (hw z z.prop) (ha' z)
  have hu (z : S) : Integrable (u z) := (hh z).1.const_mul _
  have hi : Summable (fun z : S ↦ ∫ t, ‖u z t‖) := by
    refine Summable.of_nonneg_of_le (fun z ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun z ↦ ?_) ((hsum.subtype _).mul_right M)
    dsimp [u]
    simp only [norm_mul (f.ord z : ℂ), integral_const_mul, norm_intCast]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh z).2 (abs_nonneg _)
  have he (t : ℝ) : (∑' z : S, u z t) = (logDeriv f (a + I*t) - logDeriv f w) * g t := by
    have h₁ : f (a + I*t) ≠ 0 := (ord_eq_zero_iff ..).mp (by
      by_contra hn; have := ha _ hn; norm_num at this)
    have h₂ : f w ≠ 0 := (ord_eq_zero_iff ..).mp (by
      by_contra hn; have := hw _ hn; norm_num at this)
    apply HasSum.tsum_eq
    refine (hasSum_subtype_iff_of_support_subset (f := fun z ↦ u z t) ?_).mpr ?_
    · exact fun z h' hz ↦ h' (by simp [u, hz])
    · simpa [u, mul_assoc] using (hf.hasSum_logDeriv_sub h₁ h₂).mul_right (g t)
  simp_rw [← integral_const_mul, ← he]
  apply (hasSum_subtype_iff_of_support_subset (s := S) ?_).mp
  · exact hasSum_integral_of_summable_integral_norm hu hi
  · exact fun z h' hz ↦ h' (by simp [hz])

end OAI.NumberTheory.Langlands.MerUnits
