module

public import OAI.Probability.Langlands.Cov.Hot

/-!
# Heating and cooling flows
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (Q : Point ι) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (s t : ℝ)
local notation "Mat" => Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem sameRows_smul {r : ℝ} (hr : r ≠ 0) : SameRows (r • A) A := by
  classical
  exact sameRows_iff.mpr
    ⟨⟨r • 1, by simp⟩,
     ⟨r⁻¹ • 1, by rw [Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hr]⟩⟩

theorem mul_exp_proj :
    A * (exp (s • proj A)).val = Real.exp (2*s) • A := by
  rw [val_exp_idempotent _ (rowProj_proj A).idempotent, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, (rowProj_proj A).1, sub_smul, one_smul, add_sub_cancel]

private theorem hot_add_one :
    hot (1 : Point ι) A (s+t) = hot (hot 1 A s) A t := by
  let P := exp (-proj A)
  have he (r) : hot 1 A r = pow P r := by simp [hot, ray, pow, P]
  rw [he, he, ← frame_pow_smul_pow]
  conv_rhs => rw [← (pow P s).frame_smul_one, hot_smul]
  have hm : SameRows (A * ((pow P s).frame : Mat)) A := by
    rw [Point.coe_frame, root, pow_pow, pow, log_exp, smul_neg, ← neg_smul, mul_exp_proj]
    exact sameRows_smul _ (Real.exp_pos _).ne'
  rw [hm.hot_eq, he]

theorem hot_add : hot Q A (s+t) = hot (hot Q A s) A t := by
  rw [← Q.frame_smul_one]
  simp only [hot_smul, hot_add_one]

theorem cold_add : cold Q B (s+t) = cold (cold Q B s) B t := by simp [cold, hot_add]

end OAI.Probability.Langlands.Cov
