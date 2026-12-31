module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic

/-!
# Geometry of fit

Key consequence: an exponential separation of the slope intervals,
with quantitative dependence on side sizes. This is what makes
prime estimates for stars affordable.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale

open Real

variable {s : Scale}

theorem η_pos (s : Scale) : 0 < s.η := exp_pos _

namespace Valid

variable (h : s.Valid)
include h

lemma large_1000 : 1000 ≤ s.R := (by norm_num : (1000 : ℝ) ≤ 2 ^ 100).trans h.large

lemma one : 1 ≤ s.R := by linarith only [h.large_1000]

lemma R_pos : 0 < s.R := zero_lt_one.trans_le h.one

lemma d_pos : 0 < s.d := (exp_pos _).trans_le h.d_min
lemma H_pos : 0 < s.H := (exp_pos _).trans_le h.H_min
lemma vol_pos : 0 < s.vol := mul_pos h.H_pos h.d_pos
lemma τ_pos : 0 < s.τ := (exp_pos _).trans_le h.τ_min
lemma ε_pos : 0 < s.ε := mul_pos (pow_pos h.R_pos _) h.τ_pos

lemma tiny (k : ℕ) (hk : k ≤ 4) : s.R ^ k * s.τ ≤ 1 / 1000 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000), mul_right_comm, mul_comm _ s.τ]
  refine le_trans ?_ h.small
  apply mul_le_mul_of_nonneg_left _ h.τ_pos.le
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ h.one hk) h.large_1000
    (by norm_num) (pow_nonneg h.R_pos.le _)

lemma τ_tiny : s.τ ≤ 1 / 1000 := by simpa only [pow_zero, one_mul] using h.tiny 0 (by decide)

lemma Rτ_tiny : s.R * s.τ ≤ 1 / 1000 := by simpa only [pow_one] using h.tiny 1 (by decide)

lemma η_le : s.η ≤ s.τ :=
  (exp_le_exp.mpr (by linarith only [h.one] : -4 * s.R ≤ -s.R)).trans h.τ_min

lemma ε_large (k : ℕ) (hk : k ≤ 200) : s.R ^ k * s.τ ≤ s.ε :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hk) h.τ_pos.le

end Valid

variable {L : Type*} [Finite L] {Q U : Side L}

lemma High.horiz (hu : s.High U) : U.horiz ≤ 2 * s.R := by
  refine hu.horiz_le.trans ?_
  rw [Seg.span]
  linarith only [hu.lo, hu.hi]

lemma Low.ord (hq : s.Low Q) (h : s.Valid) : Q.lowOrd s.d ≤ s.τ * s.H := by
  have e : Q.lowOrd s.d ^ 2 * Q.vert = Q.lowOrd s.d * s.d := by
    rw [sq, mul_assoc, hq.lowOrd_mul_vert]
  have g : Q.lowOrd s.d ^ 2 * Q.vert ≤ s.τ * s.vol :=
    (mul_le_mul_of_nonneg_left hq.vert_lt_exp_hi.le (sq_nonneg _)).trans hq.fit
  rw [e, vol, ← mul_assoc] at g
  exact le_of_mul_le_mul_right g h.d_pos

lemma High.ratio (hu : s.High U) (h : s.Valid) {w : ℝ} (hw : w ≤ s.τ * s.H) :
    w / U.highOrd s.H ≤ 2 * s.R * s.τ := by
  have pu := hu.highOrd_pos h.H_pos
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.horiz pu.le) h.τ_pos.le
  rw [hu.highOrd_mul_horiz] at g
  rw [div_le_iff₀ pu]
  exact (hw.trans g).trans (le_of_eq (by ring))

/-- Both sides fit. -/
structure Fit (s : Scale) (Q U : Side L) : Prop extends s.Valid where
  low : s.Low Q
  high : s.High U

namespace Fit

variable (h : s.Fit Q U)
include h

lemma cross :
    exp ((Q.I.hi + U.I.hi) / 2) ≤ s.τ * Q.vert * U.horiz := by
  have w := h.low.lowOrd_pos h.d_pos
  have u := h.high.highOrd_pos h.H_pos
  have key : (Q.lowOrd s.d * U.highOrd s.H) * exp ((Q.I.hi + U.I.hi) / 2) ≤ s.τ * s.vol := by
    apply le_of_sq_le_sq _ (mul_pos h.τ_pos h.vol_pos).le
    rw [mul_pow, sq (exp _), ← exp_add, add_halves, exp_add, mul_pow, mul_mul_mul_comm]
    rw [sq (s.τ * s.vol)]
    exact mul_le_mul h.low.fit h.high.fit
      (mul_nonneg (sq_nonneg _) (exp_pos _).le) (mul_pos h.τ_pos h.vol_pos).le
  apply le_of_mul_le_mul_left _ (mul_pos w u)
  refine key.trans (le_of_eq ?_)
  calc
    _ = s.τ * ((U.highOrd s.H * U.horiz) * (Q.lowOrd s.d * Q.vert)) := by
      rw [h.low.lowOrd_mul_vert, h.high.highOrd_mul_horiz]
      rfl
    _ = _ := by ring

lemma sep_strong :
    exp ((U.I.hi - Q.I.lo) / 2) * exp Q.I.hi ≤ s.R * s.τ * U.horiz * Q.vert := by
  have g : exp (Q.I.span / 2) ≤ s.R :=
    (exp_le_exp.mpr (half_le_self h.low.pos.span_pos.le)).trans h.low.span
  calc
    _ = exp (Q.I.span / 2) * exp ((Q.I.hi + U.I.hi) / 2) := by
      rw [← exp_add, ← exp_add, Seg.span]
      ring_nf
    _ ≤ s.R * (s.τ * Q.vert * U.horiz) :=
      mul_le_mul g h.cross (exp_pos _).le h.R_pos.le
    _ = _ := by ring

lemma sep :
    exp ((U.I.hi - Q.I.lo) / 2) ≤ s.R * s.τ * U.horiz := by
  apply le_of_mul_le_mul_right (h.sep_strong.trans _) (exp_pos _)
  exact mul_le_mul_of_nonneg_left h.low.vert_lt_exp_hi.le
    (mul_pos (mul_pos h.R_pos h.τ_pos) h.high.horiz_pos).le

lemma log_gap : log s.R ≤ Q.I.lo - U.I.hi := by
  have g : exp ((U.I.hi - Q.I.lo) / 2) * s.R ≤ 2 * (s.R ^ 3 * s.τ) := by
    have h0 := mul_pos h.R_pos h.τ_pos
    have h1 := h.sep.trans (mul_le_mul_of_nonneg_left h.high.horiz h0.le)
    exact (mul_le_mul_of_nonneg_right h1 h.R_pos.le).trans (le_of_eq (by ring))
  have k : exp ((U.I.hi - Q.I.lo) / 2 + log s.R) ≤ exp 0 := by
    rw [exp_add, exp_log h.R_pos, exp_zero]
    linarith only [g, h.tiny 3 (by decide)]
  linarith only [exp_le_exp.mp k, log_nonneg h.one]

lemma span_gap : Q.I.span ≤ Q.I.lo - U.I.hi :=
  ((le_log_iff_exp_le h.R_pos).mpr h.low.span).trans h.log_gap

lemma gap_pos : 0 < Q.I.lo - U.I.hi :=
  h.low.pos.span_pos.trans_le h.span_gap

lemma sep_low {p : ℝ} (hp : Q.I.lo - U.I.hi ≤ p) :
    exp (-p) ≤ s.R * s.τ * U.horiz :=
  (exp_le_exp.mpr (show -p ≤ (U.I.hi - Q.I.lo) / 2 by
    linarith only [hp, h.gap_pos])).trans h.sep

lemma sep_high {t : ℝ} (ht : t ≤ U.I.hi) :
    exp t ≤ (2 * s.R * s.τ) * Q.vert := by
  have g : exp t ≤ exp ((Q.I.hi + U.I.hi) / 2) :=
    exp_le_exp.mpr (by linarith only [ht, h.low.pos.lt, h.gap_pos])
  rw [mul_assoc (2 * s.R), mul_comm (2 * s.R)]
  exact (g.trans h.cross).trans (mul_le_mul_of_nonneg_left h.high.horiz
    (mul_pos h.τ_pos h.low.vert_pos).le)

end Fit

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale
