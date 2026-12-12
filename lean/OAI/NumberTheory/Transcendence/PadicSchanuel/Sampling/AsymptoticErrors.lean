module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.FiniteRowEstimates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationTolerances

/-!
# Error bounds for two-place calibration

The step size is `1 / K`. The dimension budget controls the logarithmic
error at both places. Common tests have error negligible compared with the
selected p-adic mass. One-sided tests have error tending to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter

variable {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p)

def stride (n : ℕ) : ℝ := 1 / j.plan.K n

lemma stride_pos (n) : 0 < stride j n := one_div_pos.mpr (j.plan.K_pos n)

private lemma budget_stride : j.plan.Budget (fun n _ => stride j n) := by
  refine ⟨1, .of_forall fun n => .of_forall fun _ => ?_⟩
  rw [one_mul]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (j.plan.one_lt_h n).le) (j.plan.K_pos n).le

variable {d : ℕ → ℕ → ℝ}

private lemma rest (hd : j.plan.Fits d) (f : ℕ → ℝ)
    (hf : ∀ n, 1 ≤ f n) (hle : ∀ n, f n ≤ j.plan.h n) :
    j.plan.Budget (fun n b => 4 * stride j n +
      (j.plan.t n b * f n)^2 / stride j n * Real.log (d n b) +
      100 * (j.plan.t n b * f n)) := by
  refine (((budget_stride j).const_mul (by norm_num : (0:ℝ) ≤ 4)).add ?_).add
    (.const_mul (.tiny (.of_forall fun n => by
      simpa only [zero_mul] using (j.plan.t_small n).mul_const (f n))) (by norm_num))
  obtain ⟨a, ha, hbounded⟩ := hd.bounded.witness
  refine ⟨a, hbounded.mono fun n hn => hn.mono fun b hb => ?_⟩
  dsimp only
  rw [stride, one_div, div_inv_eq_mul, le_div_iff₀ (j.plan.K_pos n)]
  apply le_trans (b := a * f n ^ 2)
  · linear_combination (f n)^2 * hb
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (zero_le_one.trans (hf n)) (hle n) 2).trans
      (pow_le_pow_right₀ (j.plan.one_lt_h n).le (by decide))) (zero_le_one.trans ha)

variable {η ε : ℝ}

lemma loss_arc (hd : j.plan.Fits d) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud,
      loss (j.plan.t n b) (stride j n) (d n b) (δ * j.massFloor n)
        (j.arc δ n b) / ε ≤ η := by
  have pos : 0 < η * ε / 204 := by positivity
  have h := (rest j hd (fun _ => 1) (fun _ => le_rfl)
    (fun n => (j.plan.one_lt_h n).le)).small pos
  refine ⟨_, pos, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  rw [loss, CalibrationProblem.arc, mul_div_cancel₀ _ (j.plan.t_pos n b).ne', div_le_iff₀ hε]
  rw [mul_one] at hb
  linarith only [hb, mul_le_of_le_one_right pos.le (j.massFloor_le_one n)]

lemma loss_common (hd : j.plan.Fits d) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud,
      loss (j.T n b) (stride j n) (d n b) (δ * j.massFloor n)
        (j.common δ n b) / ε ≤ η * j.massFloor n := by
  have pos : 0 < η * ε / 204 := by positivity
  have h := j.budget_small (rest j hd _ (fun n => (j.plan.one_lt_h n).le)
    (fun _ => le_rfl)) pos
  refine ⟨_, pos, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  rw [loss, CalibrationProblem.common, mul_div_cancel₀ _ (j.T_pos n b).ne', div_le_iff₀ hε, CalibrationProblem.T]
  linarith only [hb]

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
