module

public import OAI.NumberTheory.Langlands.Probe.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Angle losses
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open Filter Topology
open scoped Real

section
variable {z : ℂ}


private lemma arg_bounds (h : 0 < z.im) : 0 < z.arg ∧ z.arg < π := by
  have pos : 0 < Real.sin z.arg := by
    have nz : z ≠ 0 := by rintro rfl; simp at h
    rw [Complex.sin_arg]
    positivity
  constructor
  · refine (Complex.arg_nonneg_iff.mpr h.le).lt_of_ne ?_
    intro e
    rw [← e, Real.sin_zero] at pos
    exact lt_irrefl _ pos
  · refine z.arg_le_pi.lt_of_ne ?_
    intro e
    rw [e, Real.sin_pi] at pos
    exact lt_irrefl _ pos

lemma arg_arctan (h : 0 < z.im) :
    z.arg = π / 2 - Real.arctan (z.re / z.im) := by
  obtain ⟨lo, hi⟩ := arg_bounds h
  have nz : z ≠ 0 := by rintro rfl; simp at h
  have e := Real.arctan_tan (x := π/2 - z.arg) (by linarith) (by linarith)
  rw [Real.tan_eq_sin_div_cos, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Complex.sin_arg, Complex.cos_arg nz, div_div_div_cancel_right₀ (by positivity)] at e
  rw [e, sub_sub_cancel]

lemma angle_pos (h : 0 < z.im) (x : ℝ) : 0 < angle z x :=
  div_pos (arg_bounds (by simpa using h)).1 Real.pi_pos

lemma angle_lt_one (h : 0 < z.im) (x : ℝ) : angle z x < 1 :=
  (div_lt_one Real.pi_pos).mpr (arg_bounds (by simpa using h)).2

lemma angle_eq (h : 0 < z.im) (x : ℝ) :
    angle z x = (π / 2 - Real.arctan ((x + z.re) / z.im)) / π := by
  rw [angle, arg_arctan (by simpa using h)]
  simp

lemma angle_antitone (h : 0 < z.im) : Antitone (angle z) := by
  intro x y xy
  rw [angle_eq h, angle_eq h]
  have r : (x + z.re)/z.im ≤ (y + z.re)/z.im :=
    div_le_div_of_nonneg_right (by linarith) h.le
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.arctan_mono r) _) Real.pi_pos.le

lemma continuous_angle (h : 0 < z.im) : Continuous (angle z) := by
  rw [funext (angle_eq h)]
  fun_prop

lemma arctan_lip (x y : ℝ) :
    |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← one_mul ‖x-y‖]
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt) ?_ trivial trivial
  intro t _
  rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg t])

lemma angle_lip (h : 0 < z.im) (x y : ℝ) :
    |angle z x - angle z y| ≤ |x-y| / z.im := by
  rw [angle_eq h, angle_eq h, ← sub_div, abs_div, abs_of_pos Real.pi_pos,
    sub_sub_sub_cancel_left]
  refine (div_le_self (abs_nonneg _) (one_le_two.trans Real.two_le_pi)).trans ((arctan_lip ..).trans ?_)
  rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos h, abs_sub_comm]

lemma angle_translate (z : ℂ) (x y : ℝ) : angle (x + z) y = angle z (y + x) := by
  simp only [angle, Complex.ofReal_add, add_assoc]

lemma angle_scale (z : ℂ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    angle (c * z) (c * x) = angle z x := by
  rw [angle, angle, Complex.ofReal_mul, ← mul_add, Complex.arg_real_mul _ hc]

variable {α : Type*} {l : Filter α} {f : α → ℂ} {r x : ℝ}

lemma angle_lim_right (t : Tendsto f l (𝓝 (r : ℂ))) (p : 0 < x+r) :
    Tendsto (fun a => angle (f a) x) l (𝓝 0) := by
  have v := t.const_add (x : ℂ)
  rw [← Complex.ofReal_add] at v
  have slit : ((x+r : ℝ) : ℂ) ∈ Complex.slitPlane := .inl p
  have h := ((Complex.continuousAt_arg slit).tendsto.comp v).div_const π
  rw [Complex.arg_ofReal_of_nonneg p.le, zero_div] at h
  exact h

lemma angle_lim_left (t : Tendsto f l (𝓝 (r : ℂ)))
    (h : ∀ᶠ a in l, 0 < (f a).im) (n : x+r < 0) :
    Tendsto (fun a => angle (f a) x) l (𝓝 1) := by
  have v := t.const_add (x : ℂ)
  rw [← Complex.ofReal_add] at v
  have lim := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := ((x+r : ℝ) : ℂ)) n rfl
  rw [← div_self Real.pi_ne_zero]
  refine (lim.comp (tendsto_nhdsWithin_iff.mpr ⟨v, ?_⟩)).div_const π
  filter_upwards [h] with a ha
  simpa using ha.le

lemma angle_flip (h : 0 < z.im) {y : ℝ} (s : x + z.re = -(y + z.re)) :
    1 - angle z x = angle z y := by
  rw [angle_eq h, angle_eq h, s, neg_div, Real.arctan_neg]
  field_simp
  ring

lemma angle_far (h : 0 < z.im) {c : ℝ} (hc : 0 < c) (hx : c * z.im ≤ x + z.re) :
    angle z x ≤ c⁻¹ := by
  have u := (le_div_iff₀ h).mpr hx
  have a : Real.arctan c⁻¹ ≤ c⁻¹ := by
    have lip := (le_abs_self _).trans (arctan_lip c⁻¹ 0)
    rwa [Real.arctan_zero, sub_zero, sub_zero, abs_of_pos (by positivity)] at lip
  rw [angle_eq h, div_le_iff₀ Real.pi_pos, ← Real.arctan_inv_of_pos (hc.trans_le u)]
  exact (Real.arctan_mono (inv_anti₀ hc u)).trans
    (a.trans (le_mul_of_one_le_right (by positivity) (one_le_two.trans Real.two_le_pi)))

lemma angle_far' (h : 0 < z.im) {c : ℝ} (hc : 0 < c) (hx : x + z.re ≤ -(c * z.im)) :
    1 - angle z x ≤ c⁻¹ := by
  rw [angle_flip h (y := -x - 2*z.re) (by ring)]
  exact angle_far h hc (by linarith)

end

variable {ι : Type} [Fintype ι] (d : ι → ℕ) {z : ι → ℂ}

/-- Total dimension. -/
def dim : ℕ := ∑ i, d i

lemma right_add_left (z : ι → ℂ) (x) :
    right d z x + left d z x = dim d := by
  simp only [right, left, ← Finset.sum_add_distrib, ← mul_add, add_sub_cancel,
    mul_one, dim, Nat.cast_sum]

lemma right_nonneg (hz : z ∈ upper) (x) : 0 ≤ right d z x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (angle_pos (hz i) _).le

lemma left_nonneg (hz : z ∈ upper) (x) : 0 ≤ left d z x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
    (sub_nonneg.mpr (angle_lt_one (hz i) _).le)

lemma right_le (hz : z ∈ upper) (x) : right d z x ≤ dim d := by
  rw [← right_add_left d z x]
  exact le_add_of_nonneg_right (left_nonneg _ hz _)

lemma left_le (hz : z ∈ upper) (x) : left d z x ≤ dim d := by
  rw [← right_add_left d z x]
  exact le_add_of_nonneg_left (right_nonneg _ hz _)

omit [Fintype ι] in
lemma continuous_real : Continuous (real (ι := ι)) := by
  unfold real
  fun_prop

lemma continuous_right (hz : z ∈ upper) : Continuous (right d z) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_angle (hz i)).comp (continuous_apply i))

lemma continuous_left (hz : z ∈ upper) : Continuous (left d z) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.sub
    ((continuous_angle (hz i)).comp (continuous_apply i)))

variable {α : Type*} {l : Filter α} {f : α → ι → ℂ} {v x : ι → ℝ}

lemma right_tendsto (t : ∀ i, Tendsto (fun a => f a i) l (𝓝 (v i : ℂ)))
    (p : ∀ i, 0 < x i + v i) :
    Tendsto (fun a => right d (f a) x) l (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ
    fun i _ => (angle_lim_right (t i) (p i)).const_mul (d i : ℝ)
  simpa only [right, mul_zero, Finset.sum_const_zero] using h

lemma left_tendsto (t : ∀ i, Tendsto (fun a => f a i) l (𝓝 (v i : ℂ)))
    (h : ∀ᶠ a in l, f a ∈ upper) (p : ∀ i, x i + v i < 0) :
    Tendsto (fun a => left d (f a) x) l (𝓝 0) := by
  have e := tendsto_finsetSum Finset.univ fun i _ =>
    ((angle_lim_left (t i) (h.mono fun _ h => h i) (p i)).const_sub 1).const_mul (d i : ℝ)
  simpa only [left, sub_self, mul_zero, Finset.sum_const_zero] using e

end OAI.NumberTheory.Langlands.Probe
