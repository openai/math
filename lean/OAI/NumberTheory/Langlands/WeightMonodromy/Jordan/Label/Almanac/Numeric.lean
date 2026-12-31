module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Scale
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Numerical margins, parameterized by the fixed coarse field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real

variable {b : Base} {t j : ℕ} {H M : ℝ}

lemma L_bound (b : Base) : 1/2 ≤ L b := b.v.phaseData_valid.L_bound

lemma L_pos (b : Base) : 0 < L b := lt_of_lt_of_le (by norm_num) (L_bound _)

lemma span_bound (b : Base) : 1/2 ≤ span b := by
  apply (L_bound b).trans
  exact le_mul_of_one_le_left (L_pos _).le
    (by exact_mod_cast (show 1 ≤ b.v.inertiaDeg ℚ from b.v.phaseData_valid.f_pos))

lemma span_pos (b : Base) : 0 < span b :=
  lt_of_lt_of_le (by norm_num) (span_bound _)

lemma endpoint (hj : critical D t ≤ j) :
    Y b t ≤ exp (j * L b) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (L_pos _).le)

lemma endpoint_two (hj : 2 * critical D t ≤ j) :
    Y b t ^ 2 ≤ exp (j * L b) := by
  rw [Y, ← exp_nat_mul, ← mul_assoc]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (L_pos _).le)

namespace Scale

variable (p : Scale b t H M)

include p

lemma floor_le (hj : j ≤ t ^ 2) :
    -T t ≤ -(j * L b) - span b := by
  have hj' : (j : ℝ) ≤ R t := le_trans (by exact_mod_cast hj) p.t_sq
  have sq : R t ≤ R t ^ 2 := le_self_pow₀ p.r_one (by decide)
  rw [← neg_add', neg_le_neg_iff]
  calc
    _ ≤ R t ^ 2 + R t ^ 2 := by
      refine add_le_add ?_ (p.span_le.trans sq)
      rw [pow_two]
      exact mul_le_mul hj' p.L_le (L_pos _).le p.r_pos.le
    _ ≤ R t ^ 3 := by
      rw [← two_mul, pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.r_large) (sq_nonneg _)
    _ ≤ T t := r_pow_le p.r_one (by decide)

private lemma ord_high : R t * H ≤ T t ^ (2048+1) := by
  rw [pow_succ']
  exact mul_le_mul p.r_le p.max p.pos.le p.T_pos.le

lemma ord_top : R t * H ≤ M :=
  p.ord_high.trans ((pow_le_pow_right₀ p.T_one (by decide)).trans p.taps)

lemma deep {x : ℝ} (hx : 0 ≤ x) (le : x ≤ R t * H) (hj : critical D t ≤ j) :
    T t ^ 1024 * x ^ 3 ≤ exp (j * L b) := by
  have ord := le.trans p.ord_high
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ord _)
    (pow_nonneg p.T_pos.le 1024))
  rw [← pow_mul, ← pow_add]
  exact le_trans (pow_le_pow_right₀ p.T_one (by decide)) (p.y_large.trans (endpoint hj))

private lemma base {x : ℝ} (le : x ≤ R t * H) :
    100 * x * L b ≤ H * R t ^ 3 := by
  calc
    _ ≤ (R t * (R t * H)) * R t := by
      have hh := mul_nonneg p.r_pos.le p.pos.le
      apply mul_le_mul _ p.L_le (L_pos _).le (mul_nonneg p.r_pos.le hh)
      exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 100)).trans
        (mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.r_large) hh)
    _ = _ := by ring

lemma ready {x : ℝ} (le : x ≤ R t * H) (hj : critical D t ≤ j) :
    100 * x * L b * exp (-(j * L b)) ≤ p.dial.γ * p.dial.thick := by
  rw [exp_neg, ← div_eq_mul_inv]
  calc
    _ ≤ (H * R t ^ 3) / exp (j * L b) :=
      div_le_div_of_nonneg_right (p.base le) (exp_pos _).le
    _ ≤ (H * R t ^ 3) / Y b t := div_le_div_of_nonneg_left
      (mul_nonneg p.pos.le (pow_nonneg p.r_pos.le _)) (y_pos ..) (endpoint hj)
    _ = _ := by
      rw [p.γ, p.thick, ← div_mul_eq_mul_div, eq_inv_mul_iff_mul_eq₀ p.r_pos.ne']
      ring

lemma late {x : ℝ} (le : x ≤ R t * H) (hj : 2 * critical D t ≤ j) :
    100 * x * L b * exp (-(j * L b)) ≤ p.dial.γ * p.dial.step := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have rate := mul_nonneg p.dial.gamma_pos.le p.dial.step_pos.le
  have reach : R t ^ 6 ≤ Y b t :=
    (r_pow_le p.r_one (by decide)).trans ((le_self_pow₀ p.T_one (by decide)).trans p.y_large)
  calc
    _ ≤ H * R t ^ 3 := p.base le
    _ = p.dial.γ * p.dial.step * (Y b t * R t ^ 6) := by
      have eq := (div_eq_iff (y_pos b t).ne').mp p.step
      rw [p.γ, mul_assoc (R t)⁻¹, eq_inv_mul_iff_mul_eq₀ p.r_pos.ne']
      conv_lhs => rhs; lhs; rw [eq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left reach (y_pos ..).le).trans
        (by rw [← sq]; exact endpoint_two hj)) rate

omit p in
private lemma exp_gap (x y : ℝ) : exp y - exp x ≤ exp y * (y-x) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add, add_sub_cancel] at h
  linarith

lemma narrow {c x y : ℝ} (hc : 1 ≤ c) (hc' : c ≤ R t)
    (hx : -(critical D t * L b) - span b ≤ x)
    (hy : y ≤ -(critical D t * L b))
    (le : x ≤ y) (gap : y - x ≤ span b / R t ^ 6) :
    p.dial.Narrow (c * H * exp x) (c * H * exp y) := by
  have ch : 0 ≤ c * H := mul_nonneg (zero_le_one.trans hc) p.pos.le
  have upper : c * H * exp y ≤ p.dial.maxAlt := by
    calc
      _ ≤ (R t * H) * exp (-(critical D t * L b)) := mul_le_mul
        (mul_le_mul_of_nonneg_right hc' p.pos.le) (exp_le_exp.mpr hy)
        (exp_pos _).le (mul_nonneg p.r_pos.le p.pos.le)
      _ = _ := by
        rw [exp_neg, mul_assoc, ← div_eq_mul_inv, ← Y, p.pitch,
          ← mul_assoc, ← pow_succ', Dial.maxAlt, p.r]
  refine ⟨?_, mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) ch, upper, ?_⟩
  · calc
      _ = (H / Y b t) / R t := by
        rw [p.pitch, Dial.minAlt, p.r, eq_div_iff p.r_pos.ne']
        ring
      _ ≤ (H / Y b t) / exp (span b) :=
        div_le_div_of_nonneg_left (div_nonneg p.pos.le (y_pos ..).le)
          (exp_pos _) p.span_exp
      _ = H * exp (-(critical D t * L b) - span b) := by
        rw [exp_sub, exp_neg, ← mul_div_assoc, ← div_eq_mul_inv, Y]
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_left p.pos.le hc) (exp_le_exp.mpr hx)
        (exp_pos _).le ch
  · calc
      _ ≤ (c * H * exp y) * (y-x) := by
        rw [← mul_sub, mul_assoc (c * H)]
        exact mul_le_mul_of_nonneg_left (exp_gap ..) ch
      _ ≤ p.dial.maxAlt * (R t / R t ^ 6) :=
        mul_le_mul upper (gap.trans (div_le_div_of_nonneg_right p.span_le
          (pow_nonneg p.r_pos.le _))) (sub_nonneg.mpr le) p.dial.max_pos.le
      _ = _ := by
        rw [← mul_div_assoc, Dial.maxAlt, p.r, div_eq_iff (pow_pos p.r_pos 6).ne']
        ring

lemma budget :
    R t ^ 6 * p.dial.mesh * (10 * (H / T t)) ≤ p.dial.γ * H := by
  rw [p.γ, p.dial.mesh_cast, p.r, le_inv_mul_iff₀ p.r_pos]
  calc
    _ = (R t ^ 13 * 10) * (H / T t) := by ring
    _ ≤ T t * (H / T t) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg p.pos.le p.T_pos.le)
      apply le_trans (mul_le_mul_of_nonneg_left (le_trans (by norm_num) p.r_large)
        (pow_nonneg p.r_pos.le _))
      rw [← pow_succ]
      exact r_pow_le p.r_one (by decide)
    _ = H := mul_div_cancel₀ _ p.T_pos.ne'

lemma small : 2 * (H / T t) ≤ p.dial.γ * H := by
  rw [p.γ, le_inv_mul_iff₀ p.r_pos, ← mul_assoc]
  have le : R t * 2 ≤ T t := calc
    R t * 2 ≤ R t ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) p.r_large) p.r_pos.le
    _ ≤ T t := r_pow_le p.r_one (by decide)
  exact (mul_le_mul_of_nonneg_right le (div_nonneg p.pos.le p.T_pos.le)).trans
    (mul_div_cancel₀ _ p.T_pos.ne').le

end Scale
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
