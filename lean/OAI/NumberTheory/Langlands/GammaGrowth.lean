module

public import OAI.NumberTheory.Langlands.LFuncDigamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gamma growth

We give arguments avoiding full complex Stirling. In the right half-plane
compare to the vertical line through 1 by the mean value theorem applied
to log norm. Use reflection to reach the complementary half-plane.
-/

public section

namespace OAI.NumberTheory.Langlands

open Complex Set
open scoped Real ComplexConjugate

lemma hasDerivAt_real_log_norm {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' (x : ℂ)) (h0 : f x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖f t‖) (f' / f x).re x := by
  have hh := (h.div_const (f x)).clog (by simp [h0])
  simp only [div_self h0, div_one] at hh
  apply (hh.real_of_complex.add_const (Real.log ‖f x‖)).congr_of_eventuallyEq
  filter_upwards [h.comp_ofReal.continuousAt.eventually_ne h0] with t ht
  rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr h0),
    sub_add_cancel]

private lemma gammaReal_growth_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : (π : ℂ).arg ≠ π := by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm
  rw [Gammaℝ_def, Gammaℝ_def, ← map_neg]
  rw [← map_ofNat (starRingEnd ℂ), ← map_div₀, ← map_div₀, cpow_conj _ _ hπ, Gamma_conj]
  rw [map_ofNat, conj_ofReal, map_mul]

lemma log_norm_cos_le (z : ℂ) : Real.log ‖cos z‖ ≤ |z.im| := by
  by_cases h : cos z = 0
  · simp [h]
  rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr h), cos, norm_div]
  rw [Complex.norm_ofNat]
  rw [div_le_iff₀ (by norm_num), mul_two]
  apply (norm_add_le ..).trans
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg]
  gcongr
  · exact neg_le_abs _
  · exact le_abs_self _

private lemma cos_lower_aux {z : ℂ} (hz : 1 ≤ z.im) : Real.exp z.im ≤ 4 * ‖cos z‖ := by
  have h := norm_sub_norm_le (exp (-z*I)) (-exp (z*I))
  rw [sub_neg_eq_add, norm_neg, norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg] at h
  have h₁ := Real.add_one_le_exp z.im
  have h₂ : Real.exp (-z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [cos, norm_div, add_comm]
  rw [Complex.norm_ofNat]
  linarith

lemma log_norm_cos_lower {z : ℂ} (hz : 1 ≤ |z.im|) :
    |z.im| ≤ Real.log 4 + Real.log ‖cos z‖ := by
  have h : Real.exp |z.im| ≤ 4 * ‖cos z‖ := by
    rcases le_total 0 z.im with hz'|hz'
    · rw [abs_of_nonneg hz'] at *
      exact cos_lower_aux hz
    · rw [abs_of_nonpos hz'] at *
      simpa using cos_lower_aux (z := -z) (by rwa [neg_im])
  have h0 : 0 < ‖cos z‖ := by linarith [Real.exp_pos |z.im|]
  rwa [← Real.log_mul (by norm_num) h0.ne', Real.le_log_iff_exp_le (by positivity)]

/-- Log-norm reflection in the line through 1, for two regular arguments. -/
lemma log_norm_Gammaℝ_reflect (s : ℂ) (hs : Gammaℝ (1-s) ≠ 0) (hs' : Gammaℝ (1+s) ≠ 0) :
    Real.log ‖Gammaℝ (1-s)‖ + Real.log ‖Gammaℝ (1+s)‖ =
    - Real.log ‖cos (π*s/2)‖ := by
  rw [← Real.log_mul (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hs'),
    ← norm_mul, Gammaℝ_one_sub_mul_Gammaℝ_one_add, norm_inv, Real.log_inv]

lemma log_norm_Gammaℝ_one (t : ℝ) :
    |Real.log ‖Gammaℝ (1+t*I)‖ + π/4*abs t| ≤ 1 := by
  have hr := log_norm_Gammaℝ_reflect (t*I)
    (Gammaℝ_ne_zero_of_re_pos (by simp)) (Gammaℝ_ne_zero_of_re_pos (by simp))
  set x := π*t/2
  rw [show 1-(t:ℂ)*I = conj (1+t*I) by simp [sub_eq_add_neg], gammaReal_growth_conj, RCLike.norm_conj,
    show (π:ℂ)*(t*I)/2 = x*I by unfold x; push_cast; ring, cos_mul_I, ← ofReal_cosh,
    norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, ← Real.cosh_abs] at hr
  have hi : Real.log (Real.cosh |x|) ≤ |x| := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _), Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -|x| ≤ |x| by linarith [abs_nonneg x])]
  have lo : |x| - 1 ≤ Real.log (Real.cosh |x|) := by
    rw [Real.le_log_iff_exp_le (Real.cosh_pos _), Real.exp_sub, Real.cosh_eq]
    gcongr
    · linarith [Real.exp_pos (-|x|)]
    · linarith [Real.add_one_le_exp 1]
  have hx : |x| = π*|t|/2 := by
    unfold x; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma hasDeriv_logGamma (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Gammaℝ (u+t*I)‖) (digammaℝ (x+t*I)).re x := by
  have hn : Gammaℝ (x+t*I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa)
  have hd : DifferentiableAt ℂ Gammaℝ (x+t*I) := by
    simpa only [inv_inv] using (differentiable_Gammaℝ_inv (x+t*I)).fun_inv (inv_ne_zero hn)
  have hd' : HasDerivAt (fun z ↦ Gammaℝ (z+t*I)) (deriv Gammaℝ (x+t*I)) (x:ℂ) := by
    simpa only [mul_one] using! hd.hasDerivAt.comp (x:ℂ)
      ((hasDerivAt_id' (x:ℂ)).add_const (t*I))
  exact hasDerivAt_real_log_norm hd' hn

private lemma logGamma_eq {z : ℂ} (hz : 1 ≤ z.re) :
    ∃ x ∈ Icc 1 z.re, Real.log ‖Gammaℝ z‖ =
      Real.log ‖Gammaℝ (1+z.im*I)‖ + (z.re-1) * (digammaℝ (x+z.im*I)).re := by
  rcases hz.eq_or_lt with he|he
  · refine ⟨1, ⟨le_rfl,hz⟩, ?_⟩
    rw [← he, sub_self, zero_mul, add_zero, show (1:ℂ)+z.im*I = z by
      apply Complex.ext <;> simp [← he]]
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope
    (fun u : ℝ ↦ Real.log ‖Gammaℝ (u+z.im*I)‖)
    (fun u ↦ (digammaℝ (u+z.im*I)).re) he
    (fun u hu ↦ (hasDeriv_logGamma _ (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ hasDeriv_logGamma _ (zero_lt_one.trans hu.1))
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [h, re_add_im, ofReal_one, mul_div_cancel₀ _ (sub_ne_zero.mpr he.ne')]
  ring

private lemma log_shift {x R : ℝ} (t : ℝ) (hx : 1 ≤ x) (hR : x-1 ≤ R) :
    |Real.log (2 + ‖(x:ℂ)+t*I‖) - Real.log (2 + |t|)| ≤ Real.log (2+R) := by
  have hn : |t| ≤ ‖(x:ℂ)+t*I‖ := by simpa using abs_im_le_norm ((x:ℂ)+t*I)
  have hb : ‖(x:ℂ)+t*I‖ ≤ x+|t| := (norm_add_le ..).trans
    (by simp [abs_of_nonneg (by linarith : 0 ≤ x)])
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))),
    ← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg t, show 0 ≤ R by linarith]

private noncomputable def error (z : ℂ) :=
  Real.log ‖Gammaℝ z‖ + π/4*|z.im| - (z.re-1)/2 * Real.log (2+|z.im|)

private lemma bound_right :
    ∃ C > (0:ℝ), ∀ (z : ℂ), 1 ≤ z.re → ∀ (R : ℝ), z.re-1 ≤ R →
      |error z| ≤ 1 + R * (C + Real.log (2+R)) := by
  obtain ⟨C,hC,h⟩ := digammaℝ_sub_log_bound zero_lt_one
  refine ⟨C,hC,fun z hz R hR ↦ ?_⟩
  obtain ⟨x,hx,he⟩ := logGamma_eq hz
  set w := (x:ℂ) + z.im*I
  have hd : |(digammaℝ w).re - Real.log (2 + |z.im|) / 2| ≤ C + Real.log (2+R) := by
    have h₁ := (abs_re_le_norm _).trans (h w (by simpa [w] using hx.1))
    rw [sub_re, div_ofNat_re, ofReal_re] at h₁
    have h₂ := log_shift z.im hx.1 ((sub_le_sub_right hx.2 _).trans hR)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  rw [error, he]
  calc
    _ = |(Real.log ‖Gammaℝ (1+z.im*I)‖ + π/4*|z.im|) +
        (z.re-1)*((digammaℝ w).re - Real.log (2+|z.im|) / 2)| := by congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le ..).trans (add_le_add (log_norm_Gammaℝ_one _) ?_)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz)]
      exact mul_le_mul hR hd (abs_nonneg _) (by linarith)

private lemma bound_all :
    ∃ C > (0:ℝ), ∀ z : ℂ, Gammaℝ z ≠ 0 → ∀ R, |z.re-1| ≤ R →
      -error z ≤ 1 + R * (C + Real.log (2+R)) ∧
      (1 ≤ |z.im| → error z ≤ 1 + R * (C + Real.log (2+R)) + Real.log 4) := by
  obtain ⟨C,hC,h⟩ := bound_right
  refine ⟨C,hC,fun z hn R hR ↦ ?_⟩
  rw [abs_le] at hR
  rcases le_total 1 z.re with hz|hz
  · have he := abs_le.mp (h z hz R hR.2)
    exact ⟨neg_le.mpr he.1, fun _ ↦ he.2.trans
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))⟩
  let y := 2-z
  have hy : y.re = 2-z.re := by simp [y]
  have him : |y.im| = |z.im| := by simp [y]
  have he := abs_le.mp (h y (by linarith) R (by linarith))
  let w := (π:ℂ)*(1-z)/2
  have hw : |w.im| = π*|z.im|/2 := by
    simp [w, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have eq : error z + error y = |w.im| - Real.log ‖cos w‖ := by
    have hr := log_norm_Gammaℝ_reflect (1-z)
    rw [show 1-(1-z)=z by ring, show 1+(1-z)=y by unfold y; ring] at hr
    specialize hr hn (Gammaℝ_ne_zero_of_re_pos (by linarith))
    rw [error, error, him, hy, hw]
    linarith
  constructor
  · linarith [log_norm_cos_le w]
  intro hi
  linarith [log_norm_cos_lower (z := w) (by rw [hw]; nlinarith [Real.two_le_pi])]

lemma Gammaℝ_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n,rfl⟩
  exact hz (by simp)

/-- Sharp vertical estimate to bounded factors, uniform on closed strips. -/
lemma Gammaℝ_vertical (a b : ℝ) :
    ∃ C > (0:ℝ), ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
      |Real.log ‖Gammaℝ z‖ + π/4*|z.im| -
        (z.re-1)/2 * Real.log (2+|z.im|)| ≤ C := by
  obtain ⟨C,hC,h⟩ := bound_all
  let R := 1 + |a| + |b|
  refine ⟨1 + R * (C + Real.log (2+R)) + Real.log 4, ?_, fun z hz hi ↦ ?_⟩
  · have hr : 0 < R := by unfold R; positivity
    have := Real.log_nonneg (show 1 ≤ 2+R by linarith)
    have := Real.log_nonneg (show 1 ≤ 4 by norm_num)
    positivity
  · have hne := Gammaℝ_ne_zero_of_im (abs_pos.mp (zero_lt_one.trans_le hi))
    have hzR : |z.re-1| ≤ R := by
      unfold R; rw [abs_le]
      constructor <;> linarith [hz.1, hz.2, neg_le_abs a, abs_nonneg a, le_abs_self b, abs_nonneg b]
    obtain ⟨h₁,h₂⟩ := h z hne R hzR
    exact abs_le.mpr ⟨neg_le.mpr (h₁.trans
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))), h₂ hi⟩

lemma Gammaℝ_inv_bound {a : ℝ} (ha : 1 < a) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ‖(Gammaℝ z)⁻¹‖ ≤ Real.exp (C * (1 + ‖z‖) ^ a) := by
  obtain ⟨C,hC,h⟩ := bound_all
  let d := a-1
  have hd : 0 < d := sub_pos.mpr ha
  let B := (3:ℝ)^d / d
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 + (C + B) + π/4 + B, by positivity, fun z ↦ ?_⟩
  by_cases hz : Gammaℝ z = 0
  · rw [hz, inv_zero, norm_zero]; positivity
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (inv_ne_zero hz)), norm_inv, Real.log_inv]
  set R := 1 + ‖z‖
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  have hx : |z.re-1| ≤ R := by
    unfold R; rw [abs_le]
    constructor <;> linarith [abs_le.mp (abs_re_le_norm z)]
  have ht : |z.im| ≤ R := by unfold R; linarith [abs_im_le_norm z]
  have hl : Real.log (2+R) ≤ B*R^d := by
    calc
      _ ≤ Real.log (3*R) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ (3*R)^d/d := Real.log_le_rpow_div (by positivity) hd
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith)]; unfold B; ring
  have hr := Real.one_le_rpow hR hd.le
  have hr' := le_mul_of_one_le_right (by linarith : 0 ≤ R) hr
  calc
    _ = -error z + π/4 * |z.im| + ((1-z.re)/2) * Real.log (2+|z.im|) := by unfold error; ring
    _ ≤ 1 + R * (C + Real.log (2+R)) + π/4 * |z.im| +
        R * Real.log (2+|z.im|) :=
      add_le_add (by gcongr; exact (h z hz R hx).1)
        (mul_le_mul_of_nonneg_right (by linarith [abs_le.mp hx])
          (Real.log_nonneg (by linarith [abs_nonneg z.im])))
    _ ≤ R * R^d + R * (C*R^d + B*R^d) + π/4*(R*R^d) + R*(B*R^d) := by
      have hlt : Real.log (2+|z.im|) ≤ B*R^d :=
        (Real.log_le_log (by positivity) (by linarith : 2 + |z.im| ≤ 2 + R)).trans hl
      have := hR.trans hr'
      have := ht.trans hr'
      have := le_mul_of_one_le_right hC.le hr
      gcongr
    _ = _ := by rw [show a = d+1 by unfold d; ring, Real.rpow_add_one (by linarith)]; ring

end OAI.NumberTheory.Langlands
