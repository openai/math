module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Maximum

/-!
# Constants for thermal bit

Explicit rates, using Shear peak uniform constant.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Low
open OAI.NumberTheory.Transcendence.Schanuel

/-- Width scale. -/
def width (R : ℝ) := max 2 R * ThermalSystem.peak

/-- Decay amplitude and rate for a controlled bit shear, at
temperatures bounded by R. -/
def C (R : ℝ) := 48 * width R
def s (R : ℝ) := 1/(2 * width R)

def price (R a : ℝ) := C R * Real.exp (-s R * a)

variable (R : ℝ)

theorem width_big : 1 ≤ width R :=
  one_le_mul_of_one_le_of_one_le (le_max_of_le_left (by norm_num)) ThermalSystem.one_le_peak

theorem C_pos : 0 < C R := by have := width_big R; unfold C; positivity

theorem s_pos : 0 < s R := by have := width_big R; unfold s; positivity

theorem s_le : s R ≤ 1 := by
  apply one_div_le_one_div_of_le zero_lt_one (show 1 ≤ 2 * width R by linarith [width_big R])
    |>.trans_eq (one_div_one)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Low
