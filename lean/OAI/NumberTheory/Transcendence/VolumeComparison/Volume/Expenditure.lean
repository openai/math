module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget

/-!
# Expenditures

Fixed format multipliers in the estimate. No optimization intended.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

def allowance (N : ℝ) : ℝ :=
  128 * (max 1 N)^6

def swellFactor (N : ℝ) : ℝ :=
  3 ^ ⌈3 * N⌉₊

/-- The format multiplier (used liberally). -/
def invoice (N : ℝ) : ℝ :=
  1000000 * swellFactor N * (allowance N)^2

theorem N_le_allowance (N : ℝ) : max 1 N ≤ allowance N := by
  have h := le_max_left 1 N
  unfold allowance
  exact (le_self_pow₀ h (by decide : (6:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem one_le_allowance (N : ℝ) : 1 ≤ allowance N :=
  (le_max_left ..).trans (N_le_allowance N)

theorem one_le_swellFactor (N : ℝ) : 1 ≤ swellFactor N := one_le_pow₀ (by norm_num)

theorem invoice_pos (N : ℝ) : 0 < invoice N := by
  have := one_le_allowance N
  have := one_le_swellFactor N
  unfold invoice
  positivity

theorem invoice_monotone : Monotone invoice := by
  intro a b hab
  unfold invoice allowance swellFactor
  gcongr

  norm_num

theorem allowance_le_invoice (N : ℝ) : 4 * allowance N ≤ invoice N := by
  have := one_le_allowance N
  have := one_le_swellFactor N
  unfold invoice
  gcongr
  · linarith
  · exact le_self_pow₀ (one_le_allowance _) (by decide)

theorem one_le_invoice (N : ℝ) : 1 ≤ invoice N := by
  linarith [one_le_allowance N, allowance_le_invoice N]

namespace Puiseux.GrowthBudget
variable {J K : Type} [Fintype J] [Field K] [NumberField K]
variable {e : J → ℕ+} (s : GrowthBudget K e)

/-- The normalized error allowance `(format constant) * (A/k + A δ)`. -/
def rate (d : Level) (N : ℝ) (S : J → ℝ) (A : ℝ) : ℝ :=
  invoice N * (A * (1 / d.k + s.delta d.lam d.R S))

theorem rate_nonneg {d : Level} {N : ℝ} {S : J → ℝ} (hS : 0 ≤ S) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ s.rate d N S A :=
  mul_nonneg (invoice_pos _).le (mul_nonneg hA
    (add_nonneg (one_div_nonneg.mpr d.k_pos.le) (s.delta_nonneg d.lam_pos.le d.R_pos.le hS)))

end Puiseux.GrowthBudget

end OAI.NumberTheory.Transcendence.VolumeComparison
