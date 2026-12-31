module

public import OAI.NumberTheory.Langlands.PriceDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Elementary sector calculations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Real ComplexConjugate

variable (p q : ℝ) (z w : ℂ)

@[simp] lemma ray_zero : ray 0 = 1 := by simp [ray]

lemma ray_one : ray 1 = -1 := by
  rw [ray, mul_one, Complex.exp_pi_mul_I]

lemma ray_half : ray (1 / 2) = Complex.I := by
  rw [ray, mul_one_div, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

lemma ray_add : ray (p + q) = ray p * ray q := by
  rw [ray, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, ray, ray]

lemma ray_add_one : ray (p + 1) = -ray p := by rw [ray_add, ray_one, mul_neg_one]

lemma ray_add_half : ray (p + 1 / 2) = ray p * Complex.I := by rw [ray_add, ray_half]

lemma ray_neg : ray (-p) = conj (ray p) := by
  rw [ray, ray, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

@[simp] lemma norm_ray : ‖ray p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma ray_ne_zero : ray p ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ray]; exact one_ne_zero)

lemma ray_sub : ray (p - q) = ray p / ray q :=
  (eq_div_iff (ray_ne_zero q)).mpr (by rw [← ray_add, sub_add_cancel])

lemma ray_re : (ray p).re = Real.cos (π * p) := Complex.exp_ofReal_mul_I_re _

lemma ray_im : (ray p).im = Real.sin (π * p) := Complex.exp_ofReal_mul_I_im _

@[fun_prop] lemma continuous_ray : Continuous ray := by unfold ray; fun_prop

lemma norm_ray_sub_le : ‖ray p - ray q‖ ≤ π * |p - q| := by
  suffices ‖ray (p - q) - 1‖ ≤ π * |p - q| by
    rw [ray_sub, div_sub_one (ray_ne_zero q), norm_div, norm_ray, div_one] at this
    exact this
  rw [ray, mul_comm]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]

/-- Real projection as a continuous linear map. -/
def turnReCLM (p : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ray (-p) • ContinuousLinearMap.id ℝ ℂ)

/-- Imaginary projection as a continuous linear map. -/
def turnImCLM (p : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ray (-p) • ContinuousLinearMap.id ℝ ℂ)

@[simp] lemma turnReCLM_apply : turnReCLM p z = turnRe p z := rfl

@[simp] lemma turnImCLM_apply : turnImCLM p z = turnIm p z := rfl

@[simp] lemma turnRe_zero : turnRe p 0 = 0 := map_zero (turnReCLM p)

@[simp] lemma turnIm_zero : turnIm p 0 = 0 := map_zero (turnImCLM p)

lemma turnRe_add : turnRe p (z + w) = turnRe p z + turnRe p w := map_add (turnReCLM p) z w

lemma turnIm_add : turnIm p (z + w) = turnIm p z + turnIm p w := map_add (turnImCLM p) z w

@[simp] lemma turnRe_neg : turnRe p (-z) = -turnRe p z := map_neg (turnReCLM p) z

@[simp] lemma turnIm_neg : turnIm p (-z) = -turnIm p z := map_neg (turnImCLM p) z

lemma turnRe_sub : turnRe p (z - w) = turnRe p z - turnRe p w := map_sub (turnReCLM p) z w

lemma turnIm_sub : turnIm p (z - w) = turnIm p z - turnIm p w := map_sub (turnImCLM p) z w

lemma turnRe_smul : turnRe p (q • z) = q * turnRe p z := map_smul (turnReCLM p) q z

lemma turnIm_smul : turnIm p (q • z) = q * turnIm p z := map_smul (turnImCLM p) q z

lemma turnRe_ofReal_mul : turnRe p (q * z) = q * turnRe p z := turnRe_smul ..

lemma turnIm_ofReal_mul : turnIm p (q * z) = q * turnIm p z := turnIm_smul ..

lemma abs_turnRe_le : |turnRe p z| ≤ ‖z‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_ray, one_mul])

lemma abs_turnIm_le : |turnIm p z| ≤ ‖z‖ :=
  (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_ray, one_mul])

lemma turnRe_add_one : turnRe (p + 1) z = -turnRe p z := by
  rw [turnRe, show -(p + 1) = -p - 1 by ring, ray_sub, ray_one, div_neg, div_one,
    neg_mul, Complex.neg_re, turnRe]

lemma turnIm_add_one : turnIm (p + 1) z = -turnIm p z := by
  rw [turnIm, show -(p + 1) = -p - 1 by ring, ray_sub, ray_one, div_neg, div_one,
    neg_mul, Complex.neg_im, turnIm]

lemma turnRe_zero_left : turnRe 0 z = z.re := by rw [turnRe, neg_zero, ray_zero, one_mul]

lemma turnIm_zero_left : turnIm 0 z = z.im := by rw [turnIm, neg_zero, ray_zero, one_mul]

lemma turnRe_ray : turnRe p (ray q) = Real.cos (π * (q - p)) := by
  rw [turnRe, ← ray_add, add_comm, ← sub_eq_add_neg, ray_re]

lemma turnIm_ray : turnIm p (ray q) = Real.sin (π * (q - p)) := by
  rw [turnIm, ← ray_add, add_comm, ← sub_eq_add_neg, ray_im]

lemma turnRe_ray_mul : turnRe p (ray q * z) = turnRe (p - q) z := by
  rw [turnRe, ← mul_assoc, ← ray_add, turnRe, show -(p - q) = -p + q by ring]

lemma turnIm_ray_mul : turnIm p (ray q * z) = turnIm (p - q) z := by
  rw [turnIm, ← mul_assoc, ← ray_add, turnIm, show -(p - q) = -p + q by ring]

@[fun_prop] lemma continuous_turnRe : Continuous (fun x : ℝ × ℂ => turnRe x.1 x.2) := by
  unfold turnRe
  fun_prop

@[fun_prop] lemma continuous_turnIm : Continuous (fun x : ℝ × ℂ => turnIm x.1 x.2) := by
  unfold turnIm
  fun_prop

lemma turnRe_add_half : turnRe (p + 1 / 2) z = turnIm p z := by
  rw [turnRe, neg_add_rev, ray_add, ray_neg (1 / 2), ray_half, Complex.conj_I, mul_assoc,
    neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, turnIm]

lemma turnIm_add_half : turnIm (p + 1 / 2) z = -turnRe p z := by
  rw [← turnRe_add_half, add_assoc, add_halves, turnRe_add_one]

lemma turnRe_sub_half : turnRe (p - 1 / 2) z = -turnIm p z := by
  rw [← neg_inj, ← turnIm_add_half, sub_add_cancel, neg_neg]

lemma turnIm_sub_half : turnIm (p - 1 / 2) z = turnRe p z := by
  rw [← turnRe_add_half, sub_add_cancel]

lemma sq_turnRe_add_sq_turnIm : turnRe p z ^ 2 + turnIm p z ^ 2 = ‖z‖ ^ 2 := by
  rw [turnRe, turnIm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm,
    norm_mul, norm_ray, one_mul]

lemma turnRe_add_turnIm :
    ((turnRe p z : ℂ) + turnIm p z * Complex.I) * ray p = z := by
  rw [turnRe, turnIm, Complex.re_add_im, mul_comm, ← mul_assoc, ← ray_add, add_neg_cancel,
    ray_zero, one_mul]

lemma turnRe_change :
    turnRe p z =
      Real.cos (π * (q - p)) * turnRe q z - Real.sin (π * (q - p)) * turnIm q z := by
  have h : ray (-p) * z = ray (q - p) * (ray (-q) * z) := by
    rw [← mul_assoc (ray (q - p)), ← ray_add, show q - p + -q = -p by ring]
  rw [turnRe, h, Complex.mul_re, ray_re, ray_im, turnRe, turnIm]

lemma turnIm_change :
    turnIm p z =
      Real.cos (π * (q - p)) * turnIm q z + Real.sin (π * (q - p)) * turnRe q z := by
  have h : ray (-p) * z = ray (q - p) * (ray (-q) * z) := by
    rw [← mul_assoc (ray (q - p)), ← ray_add, show q - p + -q = -p by ring]
  rw [turnIm, h, Complex.mul_im, ray_re, ray_im, turnIm, turnRe]

/-- Closed ray at phase p (includes zero). -/
def OnRay (p : ℝ) (z : ℂ) : Prop := z = (‖z‖ : ℂ) * ray p

lemma onRay_zero : OnRay p 0 := by simp [OnRay]

variable {p q z}

lemma onRay_mul_ray {r : ℝ} (hr : 0 ≤ r) : OnRay p (r * ray p) := by
  rw [OnRay, norm_mul, norm_ray, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma OnRay.eq (h : OnRay p z) : z = (‖z‖ : ℂ) * ray p := h

lemma OnRay.ray_mul (h : OnRay p z) (q : ℝ) : OnRay (q + p) (ray q * z) := by
  rw [OnRay, norm_mul, norm_ray, one_mul, ray_add, mul_left_comm]
  exact congrArg (ray q * ·) h.eq

lemma OnRay.neg (h : OnRay p z) : OnRay (p + 1) (-z) := by
  rw [OnRay, norm_neg, ray_add_one, mul_neg]
  exact congrArg Neg.neg h.eq

lemma OnRay.smul {r : ℝ} (h : OnRay p z) (hr : 0 ≤ r) : OnRay p (r • z) := by
  rw [h.eq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  exact onRay_mul_ray (mul_nonneg hr (norm_nonneg _))

lemma OnRay.turnRe_eq (h : OnRay p z) (q : ℝ) :
    turnRe q z = Real.cos (π * (p - q)) * ‖z‖ := by
  nth_rw 1 [h.eq]
  rw [turnRe_ofReal_mul, turnRe_ray, mul_comm]

lemma OnRay.turnIm_eq (h : OnRay p z) (q : ℝ) :
    turnIm q z = Real.sin (π * (p - q)) * ‖z‖ := by
  nth_rw 1 [h.eq]
  rw [turnIm_ofReal_mul, turnIm_ray, mul_comm]

lemma OnRay.turnIm_self (h : OnRay p z) : turnIm p z = 0 := by
  rw [h.turnIm_eq, sub_self, mul_zero, Real.sin_zero, zero_mul]

lemma OnRay.turnRe_self (h : OnRay p z) : turnRe p z = ‖z‖ := by
  rw [h.turnRe_eq, sub_self, mul_zero, Real.cos_zero, one_mul]

lemma onRay_of_turnIm_eq_zero (h : turnIm p z = 0) (h' : 0 ≤ turnRe p z) : OnRay p z := by
  have hf := turnRe_add_turnIm p z
  rw [h, Complex.ofReal_zero, zero_mul, add_zero] at hf
  exact hf ▸ onRay_mul_ray h'

lemma cos_pi_mul_pos {x : ℝ} (h : |x| < 1 / 2) : 0 < Real.cos (π * x) := by
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos Real.pi_pos, ← mul_one_div]
  exact mul_lt_mul_of_pos_left h Real.pi_pos

lemma cos_pi_mul_le {x y : ℝ} (h : |x| ≤ y) (hy : y ≤ 1) :
    Real.cos (π * y) ≤ Real.cos (π * x) := by
  rw [← Real.cos_abs (π * x), abs_mul, abs_of_pos Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    (mul_le_of_le_one_right Real.pi_pos.le hy) (mul_le_mul_of_nonneg_left h Real.pi_pos.le)

lemma OnRay.le_turnRe (h : OnRay p z) {d : ℝ} (hd : |p - q| ≤ d) (hd' : d ≤ 1) :
    Real.cos (π * d) * ‖z‖ ≤ turnRe q z := by
  rw [h.turnRe_eq]
  exact mul_le_mul_of_nonneg_right (cos_pi_mul_le hd hd') (norm_nonneg z)

lemma OnRay.turnIm_nonneg (h : OnRay p z) (h₀ : q ≤ p) (h₁ : p ≤ q + 1) :
    0 ≤ turnIm q z := by
  rw [h.turnIm_eq]
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h₀))
    (mul_le_of_le_one_right Real.pi_pos.le (by linarith))) (norm_nonneg z)

lemma OnRay.turnIm_pos (h : OnRay p z) (hz : z ≠ 0) (h₀ : q < p) (h₁ : p < q + 1) :
    0 < turnIm q z := by
  rw [h.turnIm_eq]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (sub_pos.mpr h₀))
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith))) (norm_pos_iff.mpr hz)

lemma OnRay.turnIm_nonpos (h : OnRay p z) (h₀ : p ≤ q) (h₁ : q ≤ p + 1) :
    turnIm q z ≤ 0 := by
  rw [← neg_nonneg, ← turnIm_neg]
  exact h.neg.turnIm_nonneg h₁ (by linarith)

lemma OnRay.turnIm_neg (h : OnRay p z) (hz : z ≠ 0) (h₀ : p < q) (h₁ : q < p + 1) :
    turnIm q z < 0 := by
  rw [← neg_pos, ← Langlands.turnIm_neg]
  exact h.neg.turnIm_pos (neg_ne_zero.mpr hz) h₁ (by linarith)

lemma exists_onRay_of_turnIm_nonneg (h : 0 ≤ turnIm p z) :
    ∃ u ∈ Set.Icc p (p + 1), OnRay u z := by
  let w := ray (-p) * z
  have hu : OnRay (w.arg / π) w := by
    rw [OnRay, ray, mul_div_cancel₀ _ Real.pi_pos.ne', Complex.norm_mul_exp_arg_mul_I]
  have h₀ : 0 ≤ w.arg / π := div_nonneg (Complex.arg_nonneg_iff.mpr h) Real.pi_pos.le
  have h₁ := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi w)
  refine ⟨_, ⟨le_add_of_nonneg_right h₀, by linarith⟩, ?_⟩
  have : ray p * w = z := by
    unfold w
    rw [← mul_assoc, ← ray_add, add_neg_cancel, ray_zero, one_mul]
  exact this ▸ hu.ray_mul p

variable {a b : ℝ}

lemma exists_onRay_of_turnIm_nonneg_nonpos (hab : a < b)
    (ha : 0 ≤ turnIm a z) (hb : turnIm b z ≤ 0) :
    ∃ p ∈ Set.Icc a b, OnRay p z := by
  by_cases hz : z = 0
  · subst z
    exact ⟨a, ⟨le_rfl, hab.le⟩, onRay_zero a⟩
  obtain ⟨p, ⟨hp, hp'⟩, hr⟩ := exists_onRay_of_turnIm_nonneg ha
  refine ⟨p, ⟨hp, le_of_not_gt fun h => ?_⟩, hr⟩
  exact hb.not_gt (hr.turnIm_pos hz h (by linarith))

lemma exists_onRay_of_turnIm_pos_nonpos (hab : a < b)
    (ha : 0 < turnIm a z) (hb : turnIm b z ≤ 0) :
    ∃ p ∈ Set.Ioc a b, OnRay p z := by
  obtain ⟨p, ⟨hp, hp'⟩, hr⟩ := exists_onRay_of_turnIm_nonneg_nonpos hab ha.le hb
  exact ⟨p, ⟨hp.lt_of_ne (by rintro rfl; exact ha.ne' hr.turnIm_self), hp'⟩, hr⟩

lemma exists_onRay_of_turnIm_nonneg_neg (hab : a < b)
    (ha : 0 ≤ turnIm a z) (hb : turnIm b z < 0) :
    ∃ p ∈ Set.Ico a b, OnRay p z := by
  obtain ⟨p, ⟨hp, hp'⟩, hr⟩ := exists_onRay_of_turnIm_nonneg_nonpos hab ha hb.le
  exact ⟨p, ⟨hp, hp'.lt_of_ne (by rintro rfl; exact hb.ne hr.turnIm_self)⟩, hr⟩

end OAI.NumberTheory.Langlands
