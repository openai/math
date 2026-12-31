module

public import OAI.NumberTheory.Langlands.PNT.EulerEst.Certificate
import OAI.NumberTheory.Langlands.PNT.Rate

/-! Extracting prime theorem rates from a certificate. -/

public section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst.Certificate

open Real
open Complex (I)

variable {K : Type} [Field K] [NumberField K]
  {D : EulerData K} {b R : ℕ} {C : ℝ} (h : Certificate D b R C)
  {T u σ : ℝ}
include h

private lemma general (τ : ℝ) (hT : 0 ≤ T)
    (hu : 1 ≤ u) (us : u ≤ 1+T) (hσ : 1/2 ≤ σ) (σ1 : σ ≤ 1)
    (ht : (1-σ)*(1+T) ≤ u)
    (hz : ∀ z, 0 < D.completed.ord z →
      z.re ≤ 1 ∧ (|z.im + τ| ≤ exp (2*u) → z.re ≤ σ)) :
    ‖theta D τ T - main b τ T‖ ≤
      120 * exp (σ*(1+T)) * (1+T) * (C * cost D b R (1+T+log (2+|τ|))) := by
  rcases le_or_gt (1/2) T with hS | hS
  · exact h.scales ⟨T,hS,u,hu,us,σ,hσ,σ1,ht⟩ τ (fun z h => by
      simpa [Hat.Scales.Good] using hz z h)
  rw [theta, (ideals K).theta_small _ hS.le, zero_sub, norm_neg, main, norm_mul,
    Complex.norm_natCast, norm_div, Complex.norm_exp]
  have hn : 1 ≤ ‖1+I*τ‖ := by simpa using Complex.re_le_norm (1+I*τ)
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re,
    Complex.I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, add_zero, one_mul]
  rw [mul_comm (b : ℝ)]
  refine mul_le_mul ((div_le_self (exp_pos T).le hn).trans ?_) ((pole_le_sizeCost ..).trans
    (h.size_le (by linarith [log_nonneg (show 1 ≤ 2+|τ| by linarith [abs_nonneg τ])])))
      (by positivity) (by positivity)
  rw [mul_right_comm]
  refine le_trans (exp_le_exp.mpr ?_) (le_mul_of_one_le_left (exp_pos _).le (by linarith))
  nlinarith

private lemma untwisted (hz : ∀ z, 0 < D.completed.ord z →
      z.re ≤ 1 ∧ (|z.im| ≤ exp (2*u) → z.re ≤ σ))
    (hT : 0 ≤ T)
    (hu : 1 ≤ u) (us : u ≤ 1+T) (hσ : 1/2 ≤ σ) (σ1 : σ ≤ 1)
    (ht : (1-σ)*(1+T) ≤ u) :
    ‖(ideals K).theta (primeCoeff D) (exp T) - exp T • (b : ℂ)‖ ≤
      240*C * exp (σ*(1+T)) * (1+T) * cost D b R (1+T) := by
  have he := h.general 0 hT hu us hσ σ1 ht (by simpa using hz)
  rw [theta, weight_zero, main_zero, abs_zero, add_zero] at he
  refine he.trans ?_
  have : cost D b R (1+T+log 2) ≤ 2 * cost D b R (1+T) :=
    cost_le _ _ _ (by norm_num) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this h.pos.le)
    (by positivity)).trans_eq (by ring)

omit h in private lemma ehalf (T : ℝ) :
    exp (1/2*(1+T)) ≤ 3 * √(exp T) := by
  have he : √(exp T) = exp (T/2) := by
    rw [← sqrt_sq (exp_pos (T/2)).le, sq, ← exp_add, add_halves]
  rw [mul_add, mul_one, exp_add, he, one_div_mul_eq_div]
  gcongr
  exact (exp_le_exp.mpr (by norm_num)).trans exp_one_lt_three.le

lemma uniform (hz : OnLine D) (X : ℝ) (hX : 1 ≤ X) :
    ‖(ideals K).theta (primeCoeff D) X - X • (b : ℂ)‖ ≤
      720*C * √X * (1 + log X) * cost D b R (1 + log X) := by
  have hT := log_nonneg hX
  have hp := h.pos
  have hz' (z : ℂ) (g : 0 < D.completed.ord z) :
      z.re ≤ 1 ∧ (|z.im| ≤ exp (2*(1+log X)) → z.re ≤ 1/2) := by rw [hz z g]; norm_num
  have he := h.untwisted hz' hT (by linarith) le_rfl le_rfl (by norm_num) (by linarith)
  have eh := ehalf (log X)
  rw [exp_log (by linarith)] at he eh
  have := cost_pos D b R (show 1 ≤ 1+log X by linarith)
  refine he.trans ?_
  rw [show 720*C = 240*C*3 by ring, mul_assoc (240*C) 3]
  gcongr

lemma sharp (hz : OnLine D) : HasSharpPNT (ideals K) (primeCoeff D) (b : ℂ) := by
  have hp := h.pos
  have := cost_pos D b R le_rfl
  refine ⟨1, zero_lt_one, 720*C * cost D b R 1, by positivity, fun X hX => ?_⟩
  refine (h.uniform hz X hX).trans ?_
  rw [mul_assoc _ X, Rate.times_sharp 1 (by linarith)]
  have hT := log_nonneg hX
  have hc : cost D b R (1 + log X) ≤ (1 + log X) * cost D b R 1 :=
    cost_le _ _ _ (by linarith) (by simp)
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

lemma osc (hz : OnLine D) :
    ∃ B > 0, ∀ (τ X : ℝ), 1 ≤ X →
      ‖(ideals K).theta (weight D τ) X - main b τ (log X)‖ ≤
        B * (√X * (1+log X)^2 * (1 + log (2 + |τ|))) := by
  have hp := h.pos
  have := cost_pos D b R le_rfl
  refine ⟨360*C * cost D b R 1, by positivity, fun τ X hX => ?_⟩
  have hT := log_nonneg hX
  have he := h.general τ hT (by linarith) le_rfl le_rfl (by norm_num) (by linarith)
    (fun z g => by rw [hz z g]; norm_num)
  have eh := ehalf (log X)
  rw [theta] at he
  rw [exp_log (by linarith)] at he eh
  refine he.trans ?_
  have hl : 0 ≤ log (2+|τ|) := log_nonneg (by linarith [abs_nonneg τ])
  have hc : cost D b R (1+log X+log (2+|τ|)) ≤
      (1+log X)*(1+log (2+|τ|)) * cost D b R 1 :=
    cost_le _ _ _ (by nlinarith) (by nlinarith)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hp.le)
    (by positivity))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left eh (by norm_num : (0:ℝ) ≤ 120)) (by positivity))
      (by positivity)).trans_eq (by ring)

omit h in private lemma poly {a : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ 4 ≤ (4/a)^4 * exp (a*u) := by
  have : u ≤ (4/a) * exp (a*u/4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith [add_one_le_exp (a*u/4)]
  refine (pow_le_pow_left₀ hu this 4).trans_eq ?_
  rw [mul_pow, ← exp_nat_mul]
  ring_nf

private lemma weak {a : ℝ} (ha : 0 < a) (hu : 1 ≤ u) (hut : u^2 = 1+T) (hT : 0 ≤ T)
    (ha' : a ≤ 1/4)
    (hz : ∀ z, 0 < D.completed.ord z →
      z.re ≤ 1 ∧ (|z.im| ≤ exp (2*u) → z.re ≤ 1-2*a/u)) :
    ‖(ideals K).theta (primeCoeff D) (exp T) - exp T • (b : ℂ)‖ ≤
      (720 * C * cost D b R 1 * (4/a)^4) * exp T * exp (-a * √T) := by
  have up : 0 < u := by linarith
  have e : (1-2*a/u)*(1+T) = (1+T)-2*a*u := by rw [← hut]; field_simp
  have sL : 1/2 ≤ 1-2*a/u := by rw [le_sub_comm, div_le_iff₀ up]; linarith
  refine (h.untwisted hz hT hu (by nlinarith) sL
    (sub_le_self _ (by positivity)) (by nlinarith)).trans ?_
  rw [e]
  have cp := h.pos
  have c1 := cost_pos D b R le_rfl
  have hc : cost D b R (1+T) ≤ (1+T) * cost D b R 1 :=
    cost_le _ _ _ (by linarith) (by simp)
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  have pe : exp (1+T-2*a*u) * (1+T)^2 ≤ 3 * (4/a)^4 * exp T * exp (-a*√T) :=
    calc
      _ ≤ exp (1+T-2*a*u) * ((4/a)^4 * exp (a*u)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [← hut, ← pow_mul]
        exact poly ha up.le
      _ = exp 1 * (4/a)^4 * exp T * exp (-a*u) := by
        rw [mul_left_comm, ← exp_add, show 1+T-2*a*u+a*u = 1+T+-a*u by ring,
          exp_add, exp_add]
        ring
      _ ≤ _ := by
        have hu' : √T ≤ u := (sqrt_le_iff).mpr ⟨up.le, by linarith⟩
        have ee : exp (-a*u) ≤ exp (-a*√T) :=
          exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu' (by linarith))
        exact mul_le_mul (by gcongr; exact exp_one_lt_three.le) ee (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_left pe (by positivity : 0 ≤ 240*C * cost D b R 1)
  convert this using 1 <;> ring

lemma standard (hz : HasRegion D) : HasPNT (ideals K) (primeCoeff D) (b : ℂ) := by
  obtain ⟨c,hc,hz⟩ := hz
  let a := min (1/4) (c/8)
  have ha : 0 < a := by unfold a; positivity
  have cp := h.pos
  have c1 := cost_pos D b R le_rfl
  refine ⟨a, ha, 720*C * cost D b R 1 * (4/a)^4, by positivity, fun X hX => ?_⟩
  rw [Rate.decay_std]
  have hT := log_nonneg hX
  generalize ht : log X = T at *
  have he : exp T = X := ht ▸ exp_log (by linarith)
  rw [← he]
  let u := √(1+T)
  have hut : u^2 = 1+T := sq_sqrt (by positivity)
  have hu : 1 ≤ u := by nlinarith [show 0 ≤ u by unfold u; positivity]
  refine h.weak ha hu hut hT (min_le_left ..) ?_
  intro z hg
  have hp : 0 < log (2+|z.im|) := log_pos (by linarith [abs_nonneg z.im])
  refine ⟨(hz z hg).trans (sub_le_self _ (by positivity)),
    fun hi => (hz z hg).trans (sub_le_sub_left ?_ _)⟩
  have hl : log (2+|z.im|) ≤ 4*u := by
    rw [log_le_iff_le_exp (by positivity), show 4*u = 2*u + 2*u by ring, exp_add]
    nlinarith [add_one_le_exp (2*u)]
  rw [div_le_div_iff₀ (by linarith) hp]
  nlinarith [show a ≤ c/8 from min_le_right ..]

end OAI.NumberTheory.Langlands.PNT.EulerEst.Certificate
