module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

noncomputable section
open Complex Filter Topology
open scoped Real

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Gross.Quadratic.Theta

/-- Exponential, period one. -/
def e : AddChar ℂ ℂ where
  toFun z := Complex.exp (2 * π * I * z)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by rw [mul_add, Complex.exp_add]

lemma e_apply (z : ℂ) : e z = Complex.exp (2 * π * I * z) := rfl

lemma e_intCast (n : ℤ) : e n = 1 := by
  rw [e_apply, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma e_eq_of_int {z w : ℂ} (n : ℤ) (h : z = w + n) : e z = e w := by
  rw [h, e.map_add_eq_mul, e_intCast, mul_one]

lemma std_eq_e {d : ℕ} [NeZero d] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod d) = e (j / (d : ℂ)) := by
  rw [e_apply, ZMod.stdAddChar_coe, mul_div_assoc]

lemma norm_e_mul (r : ℚ) (z : ℂ) :
    ‖e (r * z)‖ = Real.exp (-2 * π * r * z.im) := by
  rw [e_apply, norm_exp]
  congr 1
  simp
  ring

lemma summable_gaussian {a : ℂ} (ha : 0 < a.im) (b c : ℂ) :
    Summable (fun n : ℤ => e (a * n^2 + b * n + c)) := by
  have ha' : 0 < (2*a).im := by simpa using ha
  apply ((hasSum_jacobiTheta₂_term b ha').mul_right (e c)).summable.congr
  intro n
  rw [e.map_add_eq_mul, e_apply, jacobiTheta₂_term, e_apply]
  ring_nf

/-- Unary theta, evaluated at the scaled argument `z`. -/
def theta (h : ℚ) (z : ℂ) := ∑' n : ℤ, e ((n + h)^2 * z)

lemma hasSum_theta (h : ℚ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ => e ((n + h)^2 * z)) (theta h z) := by
  apply Summable.hasSum
  refine (summable_gaussian hz (2*h*z) (h^2*z)).congr (fun n => ?_)
  congr 1
  ring

lemma theta_shift (h : ℚ) (n : ℤ) (z : ℂ) :
    theta (h + n) z = theta h z := by
  unfold theta
  refine (tsum_congr fun k => ?_).trans ((Equiv.addRight n).tsum_eq _)
  rw [show (Equiv.addRight n) k = k+n from rfl]
  push_cast
  rw [add_comm (h:ℂ), ← add_assoc]

lemma theta_shift_z (h : ℚ) (r : ℕ) (hr : ∃ n : ℤ, r * h = n) (z : ℂ) (k : ℤ) :
    theta h (z + (r:ℂ)^2 * k) = theta h z := by
  obtain ⟨n, hn⟩ := hr
  have hn' : (r:ℂ) * h = n := by exact_mod_cast hn
  apply tsum_congr
  intro m
  apply e_eq_of_int ((r*m+n)^2 * k)
  push_cast
  rw [← hn']
  ring

lemma tendsto_theta (h : ℚ) {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Tendsto (fun x => (f x).im) l atTop) :
    ∃ c : ℂ, Tendsto (fun x => theta h (f x)) l (𝓝 c) ∧
      ((¬ ∃ n : ℤ, h = n) → c = 0) := by
  refine ⟨∑' n : ℤ, if n+h = 0 then (1:ℂ) else 0, ?_, ?_⟩
  · apply tendsto_tsum_of_dominated_convergence
      (hasSum_theta h (show 0 < I.im from by simp)).summable.norm
    · intro n
      split_ifs with hn
      · have hc : n + (h:ℂ) = 0 := by exact_mod_cast hn
        simp [hc, tendsto_const_nhds]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        have hn' : 0 < ((n+h)^2 : ℚ) := sq_pos_of_ne_zero hn
        simp_rw [← show (↑((n+h)^2:ℚ):ℂ) = (n+(h:ℂ))^2 by norm_cast, norm_e_mul]
        apply Real.tendsto_exp_atBot.comp
        apply hf.const_mul_atTop_of_neg
        rw [neg_mul, neg_mul]
        exact neg_neg_of_pos (mul_pos (by positivity) (by exact_mod_cast hn'))
    · filter_upwards [hf.eventually (eventually_ge_atTop I.im)] with x hx n
      rw [← show (↑((n+h)^2:ℚ):ℂ) = (n+(h:ℂ))^2 by norm_cast, norm_e_mul,
        norm_e_mul, Real.exp_le_exp]
      apply mul_le_mul_of_nonpos_left hx
      rw [neg_mul, neg_mul]
      simp
      positivity
  · intro hni
    have h0 (n : ℤ) : n+h ≠ 0 := fun hn => hni ⟨-n, by push_cast; linarith⟩
    simp [h0]

/-! ## Poisson -/

private def dual (z : ℂ) : ℂ := -1/(4*z)

private lemma dual_im {z : ℂ} (hz : 0 < z.im) : 0 < (dual z).im := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  simp [dual, div_im]
  rw [neg_div, neg_lt_zero]
  have := normSq_pos.mpr hz0
  positivity

/-- Principal square root factor. -/
def factor (z : ℂ) : ℂ := (I/(2*z)) ^ ((1:ℂ)/2)

lemma factor_sq (z : ℂ) : factor z ^ 2 = I/(2*z) := by
  rw [factor, ← cpow_nat_mul]
  norm_num

lemma factor_ne {z : ℂ} (hz : z ≠ 0) : factor z ≠ 0 := by
  apply mt (congr_arg (· ^ 2))
  rw [factor_sq, zero_pow (by decide)]
  exact div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) hz)

private lemma factor_scale_ratio {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    factor (r*z) / factor (r*w) = factor z / factor w := by
  have hr' : 0 < (r:ℝ)⁻¹ := by positivity
  have s (v : ℂ) (hv : v ≠ 0) :
      factor (r*v) = Complex.exp (Real.log ((r:ℝ)⁻¹) * ((1:ℂ)/2)) * factor v := by
    have hn : I/(2*v) ≠ 0 := by simp [hv]
    unfold factor
    rw [show I/(2*(r*v)) = ↑((r:ℝ)⁻¹)*(I/(2*v)) by push_cast; ring,
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr'.ne') hn),
      cpow_def_of_ne_zero hn, log_ofReal_mul hr' hn, add_mul, Complex.exp_add]
  rw [s _ hz, s _ hw, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

private def mode (z : ℂ) (h : ℚ) (l : ℤ) : ℂ :=
  e (dual z * l^2 - h*l)

private lemma poisson {z : ℂ} (hz : 0 < z.im) (h : ℚ) :
    HasSum (fun l => factor z * mode z h l) (theta h z) := by
  have hz0 : z ≠ 0 := fun he => by simp [he] at hz
  have hs : Summable (mode z h) := by
    unfold mode
    simpa only [add_zero, neg_mul, ← sub_eq_add_neg] using
      summable_gaussian (dual_im hz) (-(h:ℂ)) 0
  suffices hp : factor z * ∑' l, mode z h l = theta h z from
    hp ▸ hs.hasSum.mul_left _

  have hp : 0 < (I/(2*z)).re := by
    rw [show I/(2*z) = -2*I*dual z by unfold dual; ring]
    simpa using dual_im hz
  have eq (l : ℤ) : mode z h l =
      Complex.exp (-π * (I/(2*z)) * l^2 + 2*π*(-I*h)*l) := by
    rw [mode, e_apply, dual]
    congr 1
    ring
  simp_rw [eq]
  rw [Complex.tsum_exp_neg_quadratic hp, one_div]
  rw [← factor, mul_inv_cancel_left₀ (factor_ne hz0),
    show I*(-I*h) = h by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]]
  unfold theta
  apply tsum_congr
  intro n
  rw [e_apply, div_div_eq_mul_div, div_I]
  congr 1
  ring

/-! ## Quadratic Gauss sums and periodic Poisson -/

open ZMod (stdAddChar)

private lemma sum_complete_aux {R : Type} [CommRing R] [Fintype R]
    {k f : R} (hf : 4*k*f = -1) (l : R) (e' : AddChar R ℂ) :
    ∑ u, e' (k*u^2 - u*l) = (∑ u : R, e' (k*u^2)) * e' (f*l^2) := by
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight (2*f*l)) _ _ (fun u => ?_)
  change _ = e' (k*(u+2*f*l)^2) * _
  rw [← AddChar.map_add_eq_mul]
  apply congrArg
  linear_combination -(u*l+f*l^2)*hf

section
variable {d : ℕ} [NeZero d]

/-- Quadratic exponential sum (additive model). -/
def gauss (k : ZMod d) : ℂ :=
  ∑ u, stdAddChar (k * u^2)

lemma sum_complete {k f : ZMod d} (hf : 4*k*f = -1) (l : ZMod d) :
    ∑ u, stdAddChar (k*u^2 - u*l) = gauss k * stdAddChar (f*l^2) :=
  sum_complete_aux hf l stdAddChar

private def residueEquiv : ZMod d × ℤ ≃ ℤ :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (.refl _) (ZMod.finEquiv d).toEquiv.symm).trans
      (Int.divModEquiv d).symm)

private lemma residueEquiv_apply (u : ZMod d) (n : ℤ) :
    residueEquiv (u, n) = u.val + d*n := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    rw [add_comm (u.val:ℤ), mul_comm]
    rfl

-- Split the theta sum into residue classes to separate the rational translation k/d.
private lemma theta_split (d : ℕ) [NeZero d] (k : ℤ) {z v : ℂ}
    (hz : 0 < z.im) (hv : 0 < v.im)
    (hzv : z = k / d + v / (d:ℂ)^2) (h : ℚ)
    (hh : ∃ n : ℤ, k*h = n) (hh2 : ∃ n : ℤ, k*h^2 = n) :
    theta (d*h) z = ∑ u : ZMod d, stdAddChar ((k:ZMod d)*u^2) * theta (h+u.val/d) v := by
  apply HasSum.unique _ (hasSum_fintype _)
  refine ((residueEquiv (d := d)).hasSum_iff.mpr (hasSum_theta _ hz)).prod_fiberwise ?_
  intro u
  apply ((hasSum_theta _ hv).mul_left _).congr_fun
  intro n
  rw [Function.comp_apply, residueEquiv_apply]
  have hu := std_eq_e (d := d) (k*(u.val:ℤ)^2)
  push_cast at hu
  rw [ZMod.natCast_zmod_val] at hu
  rw [hu, ← AddChar.map_add_eq_mul, hzv]
  obtain ⟨t, ht⟩ := hh
  obtain ⟨s, hs⟩ := hh2
  apply e_eq_of_int (d*(k*n^2 + 2*n*t + s) + 2*u.val*(k*n+t))
  push_cast
  rw [← show (k:ℂ)*h = t by exact_mod_cast ht,
    ← show (k:ℂ)*(h:ℂ)^2 = s by exact_mod_cast hs]
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp
  ring

private lemma mode_shift (v : ℂ) (h : ℚ) (l : ℤ) (u : ZMod d) :
    mode v (h+u.val/d) l = stdAddChar (-(u*(l:ZMod d))) * mode v h l := by
  have hu := std_eq_e (d := d) (-(u.val*l : ℤ))
  push_cast at hu
  rw [ZMod.natCast_zmod_val] at hu
  rw [mode, mode, hu, ← e.map_add_eq_mul]
  apply congrArg
  push_cast
  ring

-- Recombine after Poisson: at each frequency the sum over classes is Gauss.
private lemma theta_combine (k : ZMod d) (f : ℤ)
    (hf : 4*k*f = -1)
    {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im)
    (he : dual w = f / (d:ℂ) + dual v) (h : ℚ) :
    ∑ u, stdAddChar (k*u^2) * theta (h+u.val/d) v =
    gauss k * (factor v / factor w) * theta h w := by
  apply HasSum.unique
    (hasSum_sum (fun u _ => (poisson hv (h+u.val/d)).mul_left (stdAddChar (k*u^2))))
  apply ((poisson hw h).mul_left _).congr_fun
  intro l
  calc
    _ = (∑ u, stdAddChar (k*u^2-u*(l:ZMod d))) * (factor v * mode v h l) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [mode_shift, sub_eq_add_neg, AddChar.map_add_eq_mul]
        rw [mul_assoc, mul_left_comm (factor _)]
    _ = _ := by
        rw [sum_complete hf]
        have hm : mode w h l =
            stdAddChar ((f:ZMod d)*(l:ZMod d)^2) * mode v h l := by
          have ht := std_eq_e (d := d) (f*l^2)
          push_cast at ht
          rw [ht, mode, mode, ← AddChar.map_add_eq_mul, he]
          apply congrArg
          ring
        have hn : factor w ≠ 0 := factor_ne (fun h => by simp [h] at hw)
        rw [hm, mul_assoc (gauss k) (_ / _), ← mul_assoc (_ / _),
          div_mul_cancel₀ _ hn, mul_assoc, mul_left_comm (factor _)]

end

/-! ## Transformation at diagonal matrices -/

/-- Argument after rescaling by the bottom-right entry. -/
def dilation (c : ℤ) (d : ℕ) (τ : ℂ) : ℂ := d * τ / (c*τ+d)

lemma dilation_im {c : ℤ} {d : ℕ} [NeZero d] {τ : ℂ}
    (ht : 0 < τ.im) (hn : c*τ+d ≠ 0) : 0 < (dilation c d τ).im := by
  have hdet : (dilation c d τ).im = d^2 * τ.im / normSq (c*τ+d) := by
    rw [dilation, div_im]
    simp only [mul_im, mul_re, add_re, add_im,
      intCast_re, intCast_im, natCast_re, natCast_im]
    ring
  rw [hdet]
  exact div_pos (mul_pos (sq_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))) ht)
    (normSq_pos.mpr hn)

lemma dilation_factor_sq (c : ℤ) (d : ℕ) {τ : ℂ} (ht : τ ≠ 0) :
    (factor (dilation c d τ) / factor τ)^2 = (c*τ+d)/d := by
  rw [div_pow, factor_sq, factor_sq, dilation]
  field_simp

lemma scale_im {z : ℂ} (hz : 0 < z.im) {r : ℕ} (hr : 0 < r) :
    0 < (r * z).im := by
  simpa using mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hr) hz

/-- Deep diagonal theta transformation. Factor ratio independent of r. -/
lemma theta_transform {τ z : ℂ} {r : ℕ} (hr : 0 < r)
    (ht : 0 < τ.im) (hz : 0 < z.im)
    {a b c : ℤ} {d : ℕ} [NeZero d]
    (had : a*d - b*c = 1) (hd : c*τ+d ≠ 0)
    (hez : z = (a*τ+b)/(c*τ+d))
    (hb : (r:ℤ) ∣ b) (hc : 4*(r:ℤ) ∣ c)
    {h : ℚ} (hh : ∃ n : ℤ, r*h = n) :
    theta h (r*z) =
      gauss ((r:ZMod d)*(b:ZMod d)) *
      (factor (dilation c d τ) / factor τ) * theta (a*h) (r*τ) := by
  have hdi := dilation_im ht hd
  have hv := scale_im hdi hr
  have hw := scale_im ht hr
  obtain ⟨f, hcf⟩ := hc
  obtain ⟨g, hbg⟩ := hb
  obtain ⟨n, hn⟩ := hh
  have ht0 : τ ≠ 0 := fun h => by simp [h] at ht
  have hw0 : dilation c d τ ≠ 0 := fun h => by simp [h] at hdi
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'

  have hk : 4 * (↑((r:ℤ)*b):ZMod d) * (f:ZMod d) = -1 := by
    rw [hcf] at had
    have hm := congrArg (Int.cast (R := ZMod d)) had
    push_cast at hm ⊢
    rw [ZMod.natCast_self] at hm
    linear_combination -hm
  have hzv :
      r*z = ↑((r:ℤ)*b) / (d:ℂ) + r*dilation c d τ / (d:ℂ)^2 := by
    have hm : (a:ℂ)*d - b*c = 1 := by exact_mod_cast had
    rw [hez, dilation]
    push_cast
    have h0 : d*(a*τ+b) = b*(c*τ+d) + τ := by linear_combination τ*hm
    have : τ*c+d ≠ 0 := by rw [mul_comm]; exact hd
    field_simp
    linear_combination h0
  have he : dual (r*τ) = (f:ℂ)/d + dual (r*dilation c d τ) := by
    have hm : (c:ℂ) = 4*r*f := by exact_mod_cast hcf
    unfold dual dilation
    field_simp
    rw [hm]
    ring
  have hshift : theta h (r*z) = theta (d*(a*h)) (r*z) := by
    have hs : d*(a*h) = h + ↑(n*g*c) := by
      have hm : (a:ℚ)*d - b*c = 1 := by exact_mod_cast had
      rw [hbg] at hm
      push_cast at hm ⊢
      rw [← hn]
      linear_combination h*hm
    rw [hs, theta_shift]
  rw [hshift, theta_split d (r*b) (scale_im hz hr) hv hzv,
    theta_combine _ f hk hv hw he,
    factor_scale_ratio hw0 ht0 hr.ne', Int.cast_mul, Int.cast_natCast]
  · refine ⟨n*b*a, ?_⟩
    push_cast
    rw [← hn]
    ring
  · refine ⟨g*(a*n)^2, ?_⟩
    rw [hbg]
    push_cast
    rw [← hn]
    ring

/-! ## Gauss sum facts for multiplier cancellation -/

section
variable {d : ℕ} [NeZero d]

lemma gauss_mul {k f : ZMod d} (hf : 4*k*f = -1) :
    gauss k * gauss f = d := by
  calc
    _ = ∑ l, ∑ u, stdAddChar (k*u^2 - u*l) := by
        simp_rw [sum_complete hf]
        rw [← Finset.mul_sum]
        rfl
    _ = ∑ u : ZMod d, if u = 0 then (d:ℂ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        simp_rw [show ∀ l : ZMod d, k*u^2-u*l=k*u^2+l*(-u) from fun _ => by ring,
          AddChar.map_add_eq_mul]
        rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d)]
        by_cases hu : u = 0 <;> simp [hu, ZMod.card]
    _ = _ := by simp

lemma gauss_stable {s : ZMod d} (hs : IsUnit s) (hsq : IsSquare s) (k : ZMod d) :
    gauss (s*k) = gauss k := by
  obtain ⟨i, rfl⟩ := hsq
  have hi := isUnit_of_mul_isUnit_left hs
  refine Fintype.sum_equiv hi.unit.mulLeft _ _ (fun u => ?_)
  have hu : hi.unit.mulLeft u = i*u := rfl
  rw [hu, show i*i*k*u^2 = k*(i*u)^2 by ring]

lemma gauss_sq (hs : IsSquare (-1 : ZMod d)) (h2 : IsUnit (2 : ZMod d))
    {k : ZMod d} (hk : IsUnit k) : gauss k ^ 2 = d := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (h2.mul hk)
  have hs' : IsSquare (-1*v^2) := hs.mul (IsSquare.sq _)
  have hu : IsUnit (-1*v^2) :=
    isUnit_one.neg.mul ((IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hv)).pow _)
  have hm : 4*k*(-1*v^2*k) = -1 := by
    rw [show 4*k*(-1*v^2*k) = -((2*k*v)^2) by ring, hv, one_pow]
  rw [← gauss_mul hm, gauss_stable hu hs', pow_two]

end

end OAI.NumberTheory.Transcendence.PadicLogarithms.Gross.Quadratic.Theta
