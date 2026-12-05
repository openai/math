module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

/-!
# A universal pin-lattice profile

One invariant transverse function used for all toric geometry pins. A neck
of width `s` in collar momentum `x` has metric `U s x` in the `dx²` direction.
Any such profile gives torsion-free **weighted** pins via the Hamiltonian
partner `V s x`. We use a pinned function *exactly* cuspidal beyond `|x|≥s`.
Its momentum primitive is also used for fan potentials.
-/

public section
noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open Filter
open scoped ContDiff
open intervalIntegral

private def d (z : ℝ) : ℝ :=
  (1 / 1600) + Real.smoothTransition (2*z^2 - 1) * (z^2 - 1/1600)

/-- Universal radial profile, used as the radial coefficient of a pinned metric.
It has a flat core for cap geometry. -/
def j (z : ℝ) : ℝ := (d z)⁻¹

/-- Hamiltonian partner, satisfies v' = z j. -/
def v (z : ℝ) : ℝ := ∫ t in 1..z, t * j t

def f' (z : ℝ) : ℝ := ∫ t in 0..z, j t

@[expose] def f (z : ℝ) : ℝ := z * f' z - v z

@[expose] def a : ℝ := f' 1 + 1

@[expose] def weight (z : ℝ) : ℝ := Real.exp (v z) * Real.sqrt (j z)

@[expose] def U (s x : ℝ) : ℝ := j (x/s) / s^2

@[expose] def V (s x : ℝ) : ℝ := v (x/s) + Real.log s

@[expose] def F (s x : ℝ) : ℝ := f (x/s) - Real.log s

private theorem d_lower (z : ℝ) : 1 / 1600 ≤ d z := by
  unfold d
  apply le_add_of_nonneg_right
  by_cases h : 2*z^2 - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)

private theorem j_denom (z : ℝ) : 0 < d z := lt_of_lt_of_le (by norm_num) (d_lower z)

theorem j_pos (z : ℝ) : 0 < j z := inv_pos.mpr (j_denom z)

theorem j_contDiff : ContDiff ℝ ∞ j := by
  unfold j
  refine ContDiff.inv ?_ (fun z => (j_denom z).ne')
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)).mul
      ((contDiff_id.pow 2).sub contDiff_const))

theorem j_neg (z : ℝ) : j (-z) = j z := by simp [j, d]

theorem j_flat {z : ℝ} (hz : |z| ≤ 0.4) : j z = 1600 := by
  have h : 2*z^2-1 ≤ 0 := by nlinarith [sq_abs z, abs_nonneg z]
  rw [j, d, Real.smoothTransition.zero_of_nonpos h]
  norm_num

theorem j_tail {z : ℝ} (hz : 1 ≤ |z|) : j z = (z^2)⁻¹ := by
  have h : 1 ≤ 2*z^2 - 1 := by nlinarith [sq_abs z, abs_nonneg z]
  rw [j, d, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

theorem j_le (z : ℝ) : j z ≤ 1600 := (inv_anti₀ (by norm_num) (d_lower z)).trans (by norm_num)

theorem sq_mul_j_le (z : ℝ) : z^2 * j z ≤ 1600 := by
  rcases le_total |z| 1 with h|h
  · exact (mul_le_of_le_one_left (j_pos z).le (by nlinarith [sq_abs z, abs_nonneg z])).trans (j_le z)
  · rw [j_tail h, mul_inv_cancel₀ (pow_ne_zero _ (abs_pos.mp (zero_lt_one.trans_le h)))]
    norm_num

theorem j_lower (z : ℝ) : (z^2+1)⁻¹ ≤ j z := by
  apply inv_anti₀ (j_denom z)
  have h : Real.smoothTransition (2*z^2 - 1) * (z^2 - 1/1600) ≤ 1 * z^2 :=
    mul_le_mul_of_nonneg_left (by linarith : z^2 - (1:ℝ)/1600 ≤ z^2)
      (Real.smoothTransition.nonneg _) |>.trans
        (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (sq_nonneg z))
  rw [d]
  linarith

private theorem primitive {g : ℝ → ℝ} (hg : Continuous g) (a z : ℝ) :
    HasDerivAt (fun x => ∫ y in a..x, g y) (g z) z :=
  integral_hasDerivAt_right (hg.intervalIntegrable ..)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem primitive_smooth {g g' : ℝ → ℝ} (hd : ∀ z, HasDerivAt g (g' z) z)
    (hs : ContDiff ℝ ∞ g') : ContDiff ℝ ∞ g := by
  rw [contDiff_infty_iff_deriv, show deriv g = g' from funext fun z => (hd z).deriv]
  exact ⟨fun z => (hd z).differentiableAt, hs⟩

private theorem primitive_unique {g h : ℝ → ℝ} {a b : ℝ} (ha : g a = h a)
    (hs : ∀ z ∈ Set.uIcc a b, ∃ d, HasDerivAt g d z ∧ HasDerivAt h d z) :
    g b = h b := by
  have hd : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun t => g t - h t) ((fun _ => (0 : ℝ)) z) z := by
    intro z hz
    obtain ⟨d, hg, hh⟩ := hs z hz
    simpa using! hg.sub hh
  have e := integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) hd intervalIntegrable_const
  simp only [ha, sub_self, sub_zero, integral_zero] at e
  exact sub_eq_zero.mp e.symm

theorem v_hasDerivAt (z : ℝ) : HasDerivAt v (z * j z) z :=
    primitive (continuous_id.mul j_contDiff.continuous) 1 z

theorem v_contDiff : ContDiff ℝ ∞ v := primitive_smooth v_hasDerivAt (contDiff_id.mul j_contDiff)

theorem v_neg (z : ℝ) : v (-z) = v z := by
  refine primitive_unique (g := fun t => v (-t)) (h := v) (a := 0) (by simp) ?_
  intro t _
  refine ⟨_, ?_, v_hasDerivAt t⟩
  simpa [j_neg] using! (v_hasDerivAt (-t)).comp t (hasDerivAt_id' t).neg

theorem v_flat {z : ℝ} (hz : |z| ≤ 0.4) : v z = 800 * z^2 + v 0 := by
  refine primitive_unique (h := fun t => 800*t^2+v 0) (a := 0) (by simp) ?_
  intro t ht
  have ht' : |t| ≤ 0.4 := by
    rw [abs_le] at *
    exact ⟨(le_min (by norm_num) hz.1).trans ht.1,
      ht.2.trans (max_le (by norm_num) hz.2)⟩
  refine ⟨_, v_hasDerivAt t, ?_⟩
  rw [j_flat ht']
  convert! (((hasDerivAt_id' t).pow 2).const_mul 800).add_const (v 0) using 1
  ring

theorem v_tail {z : ℝ} (hz : 1 ≤ |z|) : v z = Real.log z := by
  rw [← Real.log_abs]
  have e : v |z| = v z := by rcases abs_choice z with h|h <;> rw [h]; exact v_neg z
  rw [← e]
  refine primitive_unique (a := 1) (by simp [v]) ?_
  rw [Set.uIcc_of_le hz]
  intro t ht
  have h₁ : 1 ≤ t := ht.1
  have hp : 0 < t := lt_of_lt_of_le zero_lt_one h₁
  refine ⟨_, v_hasDerivAt t, ?_⟩
  rw [j_tail (by rwa [abs_of_pos hp]), show t*(t^2)⁻¹ = t⁻¹ by field_simp]
  exact Real.hasDerivAt_log hp.ne'

theorem f'_hasDerivAt (z : ℝ) : HasDerivAt f' (j z) z := primitive j_contDiff.continuous 0 z

theorem f'_contDiff : ContDiff ℝ ∞ f' := primitive_smooth f'_hasDerivAt j_contDiff

theorem f'_neg (z : ℝ) : f' (-z) = -f' z := by
  refine primitive_unique (g := fun t => f' (-t)) (h := fun t => -f' t) (a := 0)
    (by simp [f']) ?_
  intro t _
  refine ⟨_, ?_, (f'_hasDerivAt t).neg⟩
  simpa [j_neg] using! (f'_hasDerivAt (-t)).comp t (hasDerivAt_id' t).neg

theorem f'_tail {z : ℝ} (hz : 1 ≤ z) : f' z = a - z⁻¹ := by
  refine primitive_unique (h := fun t => a-t⁻¹) (a := 1) (by simp [a]) ?_
  rw [Set.uIcc_of_le hz]
  intro t ht
  have h₁ : 1 ≤ t := ht.1
  have hp : 0 < t := lt_of_lt_of_le zero_lt_one h₁
  refine ⟨_, f'_hasDerivAt t, ?_⟩
  rw [j_tail (by rwa [abs_of_pos hp])]
  simpa using! (hasDerivAt_inv hp.ne').const_sub a

theorem a_pos : 0 < a := add_pos_of_nonneg_of_pos
  (integral_nonneg zero_le_one (fun z _ => (j_pos z).le)) zero_lt_one

theorem f_hasDerivAt (z : ℝ) : HasDerivAt f (f' z) z := by
  simpa using! ((hasDerivAt_id' z).mul (f'_hasDerivAt z)).sub (v_hasDerivAt z)

theorem f_contDiff : ContDiff ℝ ∞ f := primitive_smooth f_hasDerivAt f'_contDiff

theorem f_neg (z : ℝ) : f (-z) = f z := by simp [f, f'_neg, v_neg]

theorem f_tail {z : ℝ} (hz : 1 ≤ |z|) : f z = a * |z| - Real.log z - 1 := by
  have e : f |z| = f z := by rcases abs_choice z with h|h <;> rw [h]; exact f_neg z
  rw [← e, f, f'_tail hz, v_tail (by rwa [abs_abs]), Real.log_abs]
  rw [mul_sub, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hz))]
  ring

theorem weight_pos (z : ℝ) : 0 < weight z := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (j_pos z))

theorem weight_contDiff : ContDiff ℝ ∞ weight :=
    v_contDiff.exp.mul (j_contDiff.sqrt (fun z => (j_pos z).ne'))

theorem weight_neg (z : ℝ) : weight (-z) = weight z := by simp [weight, v_neg, j_neg]

theorem weight_tail {z : ℝ} (hz : 1 ≤ |z|) : weight z = 1 := by
  have hp : 0 < |z| := zero_lt_one.trans_le hz
  rw [weight, v_tail hz, ← Real.log_abs z, Real.exp_log hp, j_tail hz,
    Real.sqrt_inv, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ hp.ne']

theorem weight_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℝ, C⁻¹ ≤ weight z ∧ weight z ≤ C := by
  let W := fun z => max (weight z) (weight z)⁻¹
  have hc : Continuous W :=
    weight_contDiff.continuous.max (weight_contDiff.continuous.inv₀ (fun z => (weight_pos z).ne'))
  obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc.continuousOn
  refine ⟨max 1 (W p), le_max_left .., ?_⟩
  intro z
  have e : W z ≤ max 1 (W p) := by
    rcases le_total |z| 1 with hz|hz
    · exact (h (abs_le.mp hz)).trans (le_max_right ..)
    · simp [W, weight_tail hz]
  obtain ⟨e₁,e₂⟩ := max_le_iff.mp e
  refine ⟨?_, e₁⟩
  simpa using inv_anti₀ (inv_pos.mpr (weight_pos z)) e₂

variable {s : ℝ}

theorem U_pos (hs : 0 < s) (x : ℝ) : 0 < U s x := div_pos (j_pos _) (pow_pos hs _)

theorem U_neg (s x : ℝ) : U s (-x) = U s x := by simp [U, neg_div, j_neg]

private theorem scale_tail {x : ℝ} (hs : 0 < s) (hx : s ≤ |x|) : 1 ≤ |x/s| := by
  rwa [abs_div, abs_of_pos hs, le_div_iff₀ hs, one_mul]

private theorem ne_tail {x : ℝ} (hs : 0 < s) (hx : s ≤ |x|) : x ≠ 0 :=
  abs_pos.mp (hs.trans_le hx)

theorem U_tail (hs : 0 < s) {x : ℝ} (hx : s ≤ |x|) : U s x = (x^2)⁻¹ := by
  rw [U, j_tail (scale_tail hs hx)]
  have := ne_tail hs hx
  field_simp

theorem U_max (hs : 0 < s) (x : ℝ) :
    U s x * (max |x| s)^2 ≤ 1600 := by
  rw [U]
  rcases max_choice |x| s with h|h
  · rw [h, sq_abs]
    refine le_trans (le_of_eq ?_) (sq_mul_j_le (x/s))
    field_simp
  · rw [h, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    exact j_le _

theorem U_lower (hs : 0 < s) (x : ℝ) : (x^2+s^2)⁻¹ ≤ U s x := by
  rw [U, le_div_iff₀ (pow_pos hs _)]
  refine le_trans (le_of_eq ?_) (j_lower (x/s))
  field_simp

theorem V_hasDerivAt (_hs : 0 < s) (x : ℝ) : HasDerivAt (V s) (x * U s x) x := by
  rw [show x * U s x = (x/s * j (x/s)) * (1/s) by rw [U]; ring]
  exact ((v_hasDerivAt (x/s)).comp x ((hasDerivAt_id' x).div_const s)).add_const _

theorem V_neg (s x : ℝ) : V s (-x) = V s x := by simp [V, neg_div, v_neg]

theorem V_tail (hs : 0 < s) {x : ℝ} (hx : s ≤ |x|) : V s x = Real.log x := by
  rw [V, v_tail (scale_tail hs hx), Real.log_div (ne_tail hs hx) hs.ne', sub_add_cancel]

theorem weight_scale (hs : 0 < s) (x : ℝ) : weight (x/s) = Real.exp (V s x) * Real.sqrt (U s x) := by
  rw [weight, V, U, Real.exp_add, Real.exp_log hs, Real.sqrt_div (j_pos _).le, Real.sqrt_sq hs.le]
  field_simp

theorem F_hasDerivAt (_hs : 0 < s) (x : ℝ) : HasDerivAt (F s) (f' (x/s)/s) x := by
  rw [div_eq_mul_one_div (f' (x/s))]
  exact ((f_hasDerivAt (x/s)).comp x ((hasDerivAt_id' x).div_const s)).sub_const _

theorem F_deriv_hasDerivAt (hs : 0 < s) (x : ℝ) : HasDerivAt (deriv (F s)) (U s x) x := by
  have e : deriv (F s) = fun x => f' (x/s)/s := funext fun x => (F_hasDerivAt hs x).deriv
  rw [e, show U s x = (j (x/s)*(1/s))/s by rw [U]; ring]
  exact ((f'_hasDerivAt (x/s)).comp x ((hasDerivAt_id' x).div_const s)).div_const s

theorem F_legendre (hs : 0 < s) (x : ℝ) : x * deriv (F s) x - F s x = V s x := by
  rw [(F_hasDerivAt hs x).deriv, F, f, V]
  ring

theorem F_neg (s x : ℝ) : F s (-x) = F s x := by simp [F, neg_div, f_neg]

theorem F_tail (hs : 0 < s) {x : ℝ} (hx : s ≤ |x|) : F s x = a * |x| / s - Real.log x - 1 := by
  rw [F, f_tail (scale_tail hs hx), Real.log_div (ne_tail hs hx) hs.ne',
    abs_div, abs_of_pos hs]
  ring

/-- Logarithmic variation of the rescaled pin disappears on the cusp. -/
theorem pinchedProfile_static_tail {z : ℝ} (hz : 1 < |z|) :
    2 * j z + z * deriv j z = 0 := by
  have e : j =ᶠ[nhds z] fun y => (y^2)⁻¹ :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hz)).mono fun y hy => j_tail hy.le
  have n : z ≠ 0 := abs_pos.mp (zero_lt_one.trans hz)
  rw [j_tail hz.le, e.deriv_eq, deriv_fun_inv'' (by fun_prop) (by positivity)]
  simp
  field_simp
  ring

theorem dz_norm (z : ℝ) : (z * j z)^2 ≤ 1600 * j z := by
  rw [mul_pow, sq (j z), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sq_mul_j_le z) (j_pos z).le

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end

end

end OAI
