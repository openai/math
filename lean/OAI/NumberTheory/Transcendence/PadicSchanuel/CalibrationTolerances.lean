module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost

/-!
# Tolerances for two-place calibration

At archimedean charge `t`, the p-adic charge is `t * h`, where
`h = K ^ a`. The required p-adic packet mass determines the tolerance
for the common comparison. The one-sided comparison also uses
an adelic tolerance and a supplementary p-adic tolerance.

Each bound holds eventually for any fixed positive error parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem

open OAI.NumberTheory.Transcendence.Schanuel
open Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration
open scoped Topology

variable {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p)

def T (n b : ℕ) : ℝ := j.plan.t n b * j.plan.h n

def massFloor (n : ℕ) : ℝ := j.plan.K n ^ (1000 * j.d.a - 1)

def common (ε : ℝ) (n b : ℕ) : ℝ := ε * j.massFloor n / j.T n b

def arc (ε : ℝ) (n b : ℕ) : ℝ := ε / j.plan.t n b

def loc (ε : ℝ) (n b : ℕ) : ℝ := ε / j.T n b

lemma T_pos (n b) : 0 < j.T n b := mul_pos (j.plan.t_pos ..) (j.plan.h_pos _)

lemma t_le_T (n b) : j.plan.t n b ≤ j.T n b :=
  le_mul_of_one_le_right (j.plan.t_pos ..).le (j.plan.one_lt_h _).le

lemma T_small (n) : Tendsto (j.T n) cloud (𝓝 0) := by
  unfold T
  simpa only [zero_mul] using (j.plan.t_small n).mul_const (j.plan.h n)

lemma massFloor_pos (n) : 0 < j.massFloor n :=
  Real.rpow_pos_of_pos (j.plan.K_pos n) _

lemma massFloor_le_one (n) : j.massFloor n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (j.plan.one_lt_K n).le
    (by linarith only [j.d.a_lt])

/-- Slack in packet mass; recording just a fraction. -/
lemma massFloor_bound (n) : j.plan.h n ^ 6 / j.plan.K n ≤ j.massFloor n := by
  rw [massFloor, Real.rpow_sub (j.plan.K_pos n), Real.rpow_one]
  apply div_le_div_of_nonneg_right _ (j.plan.K_pos n).le
  rw [Plan.h, ← Real.rpow_mul_natCast (j.plan.K_pos n).le, j.plan_a]
  exact Real.rpow_le_rpow_of_exponent_le (j.plan.one_lt_K n).le
    (by push_cast; linarith only [j.d.a_pos])

variable {ε δ : ℝ}

lemma common_le_loc (h : 0 ≤ ε) (n b) : j.common ε n b ≤ j.loc ε n b :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right h (j.massFloor_le_one n))
    (j.T_pos ..).le

lemma loc_le_arc (h : 0 ≤ ε) (n b) : j.loc ε n b ≤ j.arc ε n b :=
  div_le_div_of_nonneg_left h (j.plan.t_pos ..) (j.t_le_T n b)

lemma common_le_arc (h : 0 ≤ ε) (n b) : j.common ε n b ≤ j.arc ε n b :=
  (j.common_le_loc h n b).trans (j.loc_le_arc h n b)

lemma common_pos (h : 0 < ε) (n b) : 0 < j.common ε n b :=
  div_pos (mul_pos h (j.massFloor_pos n)) (j.T_pos ..)

lemma common_mono (h : ε ≤ δ) (n b) : j.common ε n b ≤ j.common δ n b :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (j.massFloor_pos n).le)
    (j.T_pos ..).le

lemma common_add (ε δ : ℝ) (n b) :
    j.common (ε + δ) n b = j.common ε n b + j.common δ n b :=
  by unfold common; rw [add_mul, add_div]

lemma common_halves (ε : ℝ) (n b) :
    j.common (ε / 2) n b + j.common (ε / 2) n b = j.common ε n b := by
  rw [← common_add, add_halves]

lemma eventually_common (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.common ε n b := by
  have hm := mul_pos h (j.massFloor_pos n)
  have lim := (j.T_small n).const_mul C
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds hm)] with b hb
  exact (le_div_iff₀ (j.T_pos ..)).mpr hb

lemma loc_pos (h : 0 < ε) (n b) : 0 < j.loc ε n b :=
  div_pos h (j.T_pos ..)

lemma loc_mono (h : ε ≤ δ) (n b) : j.loc ε n b ≤ j.loc δ n b :=
  div_le_div_of_nonneg_right h (j.T_pos ..).le

lemma loc_add (ε δ : ℝ) (n b) :
    j.loc (ε + δ) n b = j.loc ε n b + j.loc δ n b :=
  add_div ..

lemma loc_halves (ε : ℝ) (n b) :
    j.loc (ε / 2) n b + j.loc (ε / 2) n b = j.loc ε n b := by
  rw [← loc_add, add_halves]

lemma eventually_loc (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.loc ε n b := by
  exact (j.eventually_common h n C).mono fun _ hb => hb.trans (j.common_le_loc h.le ..)

lemma arc_pos (h : 0 < ε) (n b) : 0 < j.arc ε n b :=
  div_pos h (j.plan.t_pos ..)

lemma arc_mono (h : ε ≤ δ) (n b) : j.arc ε n b ≤ j.arc δ n b :=
  div_le_div_of_nonneg_right h (j.plan.t_pos ..).le

lemma arc_add (ε δ : ℝ) (n b) :
    j.arc (ε + δ) n b = j.arc ε n b + j.arc δ n b :=
  add_div ..

lemma arc_halves (ε : ℝ) (n b) :
    j.arc (ε / 2) n b + j.arc (ε / 2) n b = j.arc ε n b := by
  rw [← arc_add, add_halves]

lemma eventually_arc (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.arc ε n b := by
  exact (j.eventually_common h n C).mono fun _ hb => hb.trans (j.common_le_arc h.le ..)

lemma common_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.common (ε/3) n b + j.common (ε/3) n b) ≤ j.common ε n b := by
  filter_upwards [j.eventually_common (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← common_add, ← common_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

lemma arc_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.arc (ε/3) n b + j.arc (ε/3) n b) ≤ j.arc ε n b := by
  filter_upwards [j.eventually_arc (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← arc_add, ← arc_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

lemma loc_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.loc (ε/3) n b + j.loc (ε/3) n b) ≤ j.loc ε n b := by
  filter_upwards [j.eventually_loc (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← loc_add, ← loc_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

variable {c : ℕ → ℕ → ℝ}

/-- `Budget` is (upper) little-o of the packet even after amplification. -/
lemma budget_mul (hc : j.plan.Budget c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b * j.plan.h n ≤ ε * j.massFloor n := by
  filter_upwards [hc.weak, j.plan.h_grows.eventually (eventually_ge_atTop (1/ε))]
    with n hn he
  filter_upwards [hn] with b hb
  apply (mul_le_mul_of_nonneg_right hb (j.plan.h_pos n).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (j.massFloor_bound n) h.le)
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (j.plan.K_pos n).le
  have h1 : 1 ≤ ε * j.plan.h n := (div_le_iff₀' h).mp he
  simpa only [one_mul, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_right h1 (pow_nonneg (j.plan.h_pos n).le 5)

lemma budget_small (hc : j.plan.Budget c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b ≤ ε * j.massFloor n := by
  filter_upwards [j.budget_mul hc h] with n hn
  filter_upwards [hn] with b hb
  by_cases hx : 0 ≤ c n b
  · exact (le_mul_of_one_le_right hx (j.plan.one_lt_h n).le).trans hb
  exact (le_of_not_ge hx).trans (mul_nonneg h.le (j.massFloor_pos n).le)

lemma cheap_common (hc : j.plan.Cheap c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b ≤ j.common ε n b := by
  filter_upwards [j.budget_mul hc.budget h] with n hn
  filter_upwards [hn] with b hb
  rw [common, le_div_iff₀ (j.T_pos ..), T, ← mul_assoc, mul_comm (c n b)]
  exact hb

end OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem
