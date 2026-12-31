module

public import OAI.NumberTheory.Langlands.PNT.Basic

/-! Elementary facts on prime error rates. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Filter
open scoped Topology

namespace Rate
variable (r : Rate) (c T : ℝ)

@[simp] lemma decay_std : std.decay c T = exp (-c * √T) := rfl

@[simp] lemma decay_sharp : sharp.decay c T = exp (-T / 2) * (1 + T) ^ 2 := rfl

lemma nonneg : 0 ≤ r.decay c T := by
  cases r <;> simp only [decay] <;> positivity

lemma continuous : Continuous (r.decay c) := by
  cases r <;> unfold decay <;> dsimp <;> fun_prop

lemma antitone {a b : ℝ} (h : a ≤ b) : r.decay b T ≤ r.decay a T := by
  cases r with
  | std =>
    exact exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (sqrt_nonneg T))
  | sharp => exact le_rfl

/-- Sacrifice an eighth in the exponential to absorb a linear factor. -/
lemma linear_le (t : ℝ) : 1 + t ≤ 8 * exp (t / 8) := by
  linarith only [add_one_le_exp (t / 8)]

lemma quad_le {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 2 ≤ 64 * exp (t / 4) :=
  calc
    _ ≤ (8 * exp (t / 8)) ^ 2 := pow_le_pow_left₀ (by positivity) (linear_le t) _
    _ = _ := by rw [show t / 4 = t / 8 + t / 8 by ring, exp_add]; ring

lemma sharp_le {t : ℝ} (ht : 0 ≤ t) :
    sharp.decay c t ≤ 64 * exp (-t / 4) :=
  calc
    _ ≤ exp (-t / 2) * (64 * exp (t / 4)) :=
      mul_le_mul_of_nonneg_left (quad_le ht) (exp_pos _).le
    _ = _ := by rw [show -t / 4 = -t / 2 + t / 4 by ring, exp_add]; ring

lemma sharp_le_std {t : ℝ} (ht : 0 ≤ t) :
    sharp.decay c t ≤ (64 * exp 1) * std.decay 1 t :=
  (sharp_le c ht).trans (by
    rw [mul_assoc, decay_std, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    nlinarith only [sq_nonneg (√t - 2), sq_sqrt ht])

lemma tendsto {c : ℝ} (hc : 0 < c) : Tendsto (r.decay c) atTop (𝓝 0) := by
  cases r with
  | std =>
    exact tendsto_exp_atBot.comp
      (tendsto_sqrt_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  | sharp =>
    have h : Tendsto (fun t : ℝ => 64 * exp (-t / 4)) atTop (𝓝 0) := by
      simp_rw [neg_div, div_eq_mul_inv, ← neg_mul, mul_comm _ (4 : ℝ)⁻¹, mul_neg,
        ← neg_mul]
      have hh := tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : - (4 : ℝ)⁻¹ < 0))
      simpa only [mul_zero, Function.comp_apply, id_eq] using hh.const_mul 64
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (sharp.nonneg c))
      ((eventually_ge_atTop 0).mono fun _ => sharp_le c)

lemma sharp_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sharp.decay c (a+b) ≤ sharp.decay c a * sharp.decay c b := by
  simp only [decay_sharp]
  rw [show -(a+b)/2 = -a/2 + -b/2 by ring, exp_add, mul_mul_mul_comm (exp (-a/2)) _ _,
    ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  linarith only [mul_nonneg ha hb]

lemma add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    r.decay c (a+b) ≤ r.decay (c/2) a * r.decay (c/2) b := by
  cases r with
  | sharp => exact sharp_add c ha hb
  | std =>
    rw [decay_std, decay_std, decay_std, ← exp_add, ← mul_add]
    refine exp_le_exp.mpr ?_
    have h : √a + √b ≤ 2 * √(a+b) := by
      rw [two_mul]
      exact add_le_add (sqrt_le_sqrt (le_add_of_nonneg_right hb))
        (sqrt_le_sqrt (le_add_of_nonneg_left ha))
    linarith only [mul_le_mul_of_nonneg_left h hc.le]

lemma bounded {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : r.decay c t ≤ 64 := by
  cases r with
  | std =>
    refine (exp_le_one_iff.mpr ?_).trans (show (1:ℝ) ≤ 64 by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg t)
  | sharp =>
    refine (sharp_le c ht).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (show -t/4 ≤ 0 by linarith)) (by norm_num : (0:ℝ) ≤ 64)

lemma times_sharp {X : ℝ} (hX : 0 < X) :
    X * sharp.decay c (log X) = √X * (1 + log X) ^ 2 := by
  rw [decay_sharp, ← mul_assoc]
  have he : X * exp (-log X / 2) = exp (log X / 2) := by
    nth_rw 1 [← exp_log hX]
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  have hs : √X = exp (log X / 2) := by
    rw [← sqrt_sq (exp_pos _).le, pow_two, ← exp_add, add_halves, exp_log hX]
  rw [hs]

end Rate

end OAI.NumberTheory.Langlands.PNT
