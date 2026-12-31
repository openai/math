module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spools

/-!
# Master numerical bounds

The master tick t dwarfs any fixed constants. Heights have ample
slack relative to powers used for cap exponents and depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Filter

lemma Dial.depth_bounds (d : Dial) (h : 1 < d.s) :
    d.s ≤ d.depth ∧ d.depth + 1 < d.s ^ 5 := by
  have hp : 0 < d.s := by omega
  have hlo : d.s ≤ d.s ^ 4 := Nat.le_self_pow (by decide) _
  have hup : d.s ^ 4 * 2 ≤ d.s ^ 5 := Nat.mul_le_mul_left _ h
  unfold depth
  omega

namespace Run

variable (r : Run)

set_option exponentiation.threshold 1000 in
lemma s_eq (i) : (r.dial i).s = r.t i ^ 1000 := rfl

lemma depth_bounds {i} (h : 1 < r.t i) :
    r.t i ^ 1000 ≤ (r.dial i).depth ∧ (r.dial i).depth + 1 < (r.dial i).s ^ 5 := by
  rw [← r.s_eq]
  exact (r.dial i).depth_bounds (by rw [r.s_eq]; exact one_lt_pow₀ h (by decide))

lemma huge (a : ℕ) : ∀ᶠ i in UFrame.omega.f, a ≤ r.t i :=
  r.t_ultra.eventually (eventually_ge_atTop a)

lemma huge_real (a : ℝ) : ∀ᶠ i in UFrame.omega.f, a ≤ (r.t i : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  filter_upwards [r.huge n] with i hi using hn.le.trans (Nat.cast_le.mpr hi)

lemma dominates {a b : ℕ} (hab : a < b) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in UFrame.omega.f, c * (r.t i : ℝ) ^ a ≤ d * (r.t i : ℝ) ^ b := by
  filter_upwards [r.huge_real 1, r.huge_real (c / d)] with i hi hc
  apply le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀' hd).mp hc) (by positivity))
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi hab) hd.le

lemma height_sandwich (b : Bool) :
    ∀ᶠ i in UFrame.omega.f, r.t i ^ 90 ≤ r.height i b ∧ r.height i b ≤ r.t i ^ 110 := by
  obtain ⟨a, ha, hx⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i,
      a * (r.t i : ℝ) ^ 100 ≤ r.height i b ∧
      r.height i b ≤ a * (r.t i : ℝ) ^ 100 + 1 := by
    cases b
    · refine ⟨r.c.N, Nat.cast_pos.mpr r.c.N_pos, fun i => ?_⟩
      change _ ≤ (r.c.n _ : ℝ) ∧ (r.c.n _ : ℝ) ≤ _
      simp [Challenge.n]
    · refine ⟨_, mul_pos r.c.ratio_pos (Nat.cast_pos.mpr r.c.N_pos), fun i => ?_⟩
      simpa only [Challenge.n, Nat.cast_mul, Nat.cast_pow, mul_assoc]
        using r.c.n'_bounds (r.t i)
  filter_upwards [r.dominates (show 90 < 100 by decide) 1 ha,
    r.dominates (show 100 < 110 by decide) (a + 1) zero_lt_one, r.huge_real 1]
    with i hlo hup hi
  rw [one_mul] at hlo
  rw [one_mul, add_mul, one_mul] at hup
  exact_mod_cast And.intro (hlo.trans (hx i).1)
    ((hx i).2.trans ((add_le_add le_rfl (one_le_pow₀ hi)).trans hup))

lemma height_shallow (b : Bool) (K : ℝ) (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in UFrame.omega.f, K * ((r.t i : ℝ) ^ 4 + 1) ≤ ε * r.height i b := by
  filter_upwards [r.dominates (show 4 < 90 by decide) (K * 2) he, r.huge_real 1,
    r.height_sandwich b] with i hi hlo hr
  rw [mul_assoc, two_mul] at hi
  exact ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (one_le_pow₀ hlo)) hK).trans hi).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.1) he.le)

set_option exponentiation.threshold 1000 in
lemma height_motion (b : Bool) (K : ℕ) :
    ∀ᶠ i in UFrame.omega.f, K * (r.height i b + 1) ^ 2 ≤ (r.dial i).depth := by
  filter_upwards [r.huge K, r.huge 2, r.height_sandwich b] with i hK hi hh
  have pos : 0 < r.t i := r.t_pos i
  have h1 : r.height i b + 1 ≤ r.t i ^ 111 := by
    rw [show 111 = 110 + 1 from rfl, pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ hi)
    rw [mul_two]
    exact Nat.add_le_add hh.2 (pow_pos pos _)
  apply le_trans (Nat.mul_le_mul hK (Nat.pow_le_pow_left h1 _))
  rw [← pow_mul, ← pow_succ']
  exact (Nat.pow_le_pow_right pos (by decide : 111 * 2 + 1 ≤ 1000)).trans
    (r.depth_bounds hi).1

lemma exp_slack (a : ℕ) :
    ∀ᶠ i in UFrame.omega.f,
      r.t i ^ a * ((r.dial i).cap * (r.dial i).Z) ≤ r.P.p ^ (r.t i ^ 4) := by
  filter_upwards [r.huge a, r.huge 2, r.cap_le] with i ha hi hc
  have pos := r.t_pos i
  apply le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r.t i)).le a)
    (Nat.mul_le_mul hc (show (r.dial i).Z ≤ 2 ^ r.t i from le_rfl)))
  rw [← pow_mul, ← pow_add, ← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_)
    (Nat.pow_le_pow_left (Fact.out : r.P.p.Prime).two_le _)
  have h1 : r.t i * a ≤ r.t i ^ 2 := by rw [sq]; gcongr
  have h2 : r.t i ≤ r.t i ^ 2 := Nat.le_self_pow (by decide) _
  rw [show 4 = 2 + 2 from rfl, pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2))
  omega

lemma height_cap (b : Bool) :
    ∀ᶠ i in UFrame.omega.f, r.height i b * ((r.dial i).cap * (r.dial i).Z)
      ≤ r.P.p ^ (r.t i ^ 4) := by
  filter_upwards [r.height_sandwich b, r.exp_slack 110] with i hi hr
  exact (Nat.mul_le_mul_right _ hi.2).trans hr

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
