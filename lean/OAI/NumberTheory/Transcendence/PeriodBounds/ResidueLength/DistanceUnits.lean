module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters

/-!
# Arena distance units

At page n (exponent of replica number). In `Dome` units. Thus an error
is charged in Arena units by dividing by `F.unit n`.

Cf. PeriodBounds.Signal (`signal` instead includes √(log k) and a further
factor √2); elementary calculations adapted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

variable (F : ThermalInput)

def unit (n : ℕ) : ℝ := (√2)^n * F.k / √2

lemma unit_pos (n : ℕ) : 0 < F.unit n := by
  have := F.k_pos
  unfold unit
  positivity

lemma unit_sq (n : ℕ) : F.unit n ^ 2 = 2^n * F.k^2 / 2 := by
  rw [unit, div_pow, mul_pow, pow_right_comm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma unit_succ (n : ℕ) : F.unit (n+1) = √2 * F.unit n := by
  simp only [unit, pow_succ', mul_assoc, mul_div_assoc]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
