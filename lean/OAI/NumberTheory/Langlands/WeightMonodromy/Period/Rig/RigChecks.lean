module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig

/-!
# Numerical checks about the sparse scales

Write A=p^(t^30). At unshifted radius ≈ A^100 the broad window W₁ has
depth A^-95. Marker order A^11 affords this, while contact budget
≤ T A^-10 makes losses small even through W₁ A^-1.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig

open Sparse Real

variable {c : Challenge} (r : Rig c) (t : ℕ)

@[expose] def fee : ℝ := T t / r.A t ^ 10

namespace Ready

variable {r t} (h : r.Ready t)
include h

theorem T_big : 100 ≤ T t := h.tick.trans (tick_le t)

theorem T_one : 1 ≤ T t := le_trans (by norm_num) h.T_big

theorem T_pos : 0 < T t := zero_lt_one.trans_le h.T_one

theorem tick_one : 1 ≤ (t : ℝ) := le_trans (by norm_num) h.tick

theorem T_le : T t ≤ r.A t := (le_self_pow₀ h.T_one (by decide : 1024 ≠ 0)).trans h.big

theorem fee_le : r.fee t ≤ T t :=
  div_le_self h.T_pos.le (one_le_pow₀ (r.A_one t))

theorem radius : r.A t ^ 100 ≤ exp (T t) := by
  rw [← r.exp_start]
  exact exp_le_exp.mpr (((r.start_le t _).trans (le_add_of_nonneg_right r.span_pos.le)).trans
    h.shift)

theorem order : r.A t ^ 11 ≤ exp (T t) :=
  le_trans (pow_le_pow_right₀ (r.A_one t) (by decide : 11 ≤ 100)) h.radius

theorem size : Size (T t) (r.H t) (exp (T t)) where
  H_min := h.width
  H_max := calc
    _ ≤ r.A t ^ 2 := by
      rw [H, pow_two]; exact mul_le_mul_of_nonneg_left h.rate (r.A_pos t).le
    _ ≤ _ := (pow_le_pow_right₀ (r.A_one t) (by decide : 2 ≤ 100)).trans h.radius
  M_min := le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  M_max := le_rfl

theorem deep (j) : T t ^ 1024 * (r.A t ^ 11) ^ 3 ≤ exp (r.y t j) := by
  refine (mul_le_mul_of_nonneg_right h.big (pow_nonneg (pow_nonneg (r.A_pos t).le _) _)).trans ?_
  rw [← pow_mul, ← pow_succ']
  refine le_trans ?_ (exp_le_exp.mpr (r.start_le t j))
  rw [r.exp_start]
  exact pow_le_pow_right₀ (r.A_one t) (by decide)

omit h in
private theorem two_le : (2 : ℝ) ^ (t ^ 30) ≤ r.A t := by
  rw [r.A_eq]
  exact pow_le_pow_left₀ (by norm_num) (prime c) _

theorem strength (x : ℝ) (hx : -r.start t - r.span ≤ x) :
    (100 * 2^t) * ((r.denom t).val : ℝ)⁻¹ ≤ r.A t ^ 11 * exp x := by
  have he : exp (-x) ≤ r.A t ^ 101 := by
    rw [show 101 = 100+1 by rfl, pow_succ, ← r.exp_start]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.span (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hx])
  rw [r.inv_denom, mul_one_div, div_le_iff₀ (pow_pos (r.A_pos t) _),
    mul_right_comm, ← pow_add, ← div_le_iff₀ (exp_pos x), div_eq_mul_inv, ← exp_neg]
  have ht2 : (2:ℝ)^t ≤ r.A t :=
    (pow_le_pow_right₀ one_lt_two.le (Nat.le_self_pow (by decide : 30 ≠ 0) t)).trans two_le
  calc
    _ ≤ r.A t * r.A t * r.A t ^ 101 :=
      mul_le_mul (mul_le_mul (h.T_big.trans h.T_le) ht2 (by positivity) (r.A_pos t).le)
        he (exp_pos _).le (mul_nonneg (r.A_pos t).le (r.A_pos t).le)
    _ ≤ _ := by
      rw [← pow_two, ← pow_add]
      exact pow_le_pow_right₀ (r.A_one t) (by decide)

theorem miss (j : ℕ) {w : ℝ} (hw : 0 < w)
    (hres : ((r.denom t).val : ℝ)⁻¹ ≤ w * (2 ^ (t ^ 30) * (c.P.Q : ℝ) ^ j)) :
    100 * r.A t ^ 11 * r.fee t * exp (-r.y t j) / w ≤ 1 / t := by
  have hA := r.A_pos t
  have hq := zero_lt_one.trans (res c)
  have he : r.A t ^ 4 ≤ w * exp (r.y t j) := by
    rw [r.exp_y, show 100 = (4+95)+1 by rfl, pow_succ, pow_add]
    rw [r.inv_denom, div_le_iff₀ (pow_pos hA _)] at hres
    calc
      _ ≤ r.A t ^ 4 * (w * (r.A t * (c.P.Q : ℝ)^j) * r.A t ^ 95) := by
        refine le_mul_of_one_le_right (by positivity) (hres.trans ?_)
        gcongr
        exact two_le
      _ = _ := by ring
  rw [exp_neg, ← div_eq_mul_inv, div_div]
  rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le h.tick_one), one_mul, mul_comm _ w]
  apply le_trans _ he
  rw [fee, show 11 = 10+1 by rfl, pow_succ', ← mul_assoc, mul_assoc (100 * _), mul_div_cancel₀ _
    (pow_ne_zero 10 hA.ne')]
  calc
    _ ≤ r.A t * r.A t * r.A t * r.A t := by
      have := h.T_pos
      gcongr
      · exact h.T_big.trans h.T_le
      · exact h.T_le
      · exact (tick_le t).trans h.T_le
    _ = _ := by ring

theorem trace (j : ℕ) {q : ℝ} (hq : 0 < q)
    (hv : log q ≤ -(-r.y t j - r.span) + 1 / 16) :
    r.cp.C * q ^ c.P.α ≤ (c.P.p : ℝ) ^ (t^70) * (c.P.Q : ℝ) ^ (c.P.α * j) := by
  have hp := zero_lt_one.trans (one_lt_two.trans_le (prime c))
  have hQ := zero_lt_one.trans (res c)
  have hc := r.cp.C_pos
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hc.ne' (pow_ne_zero _ hq.ne'),
    log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hQ.ne'), log_pow, log_pow, log_pow,
    Nat.cast_pow, Nat.cast_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)))
    (le_trans ?_ (add_le_add h.reach le_rfl))
  rw [y]
  exact le_of_eq (by ring)

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig
