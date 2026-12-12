module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.LaurentApproximations
public import Mathlib.Algebra.Order.Round

/-!
# Scalar units with prescribed scaled logarithms

Rounding the prescribed shift gives a unit with uniformly bounded logarithmic error at either place.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open MetricComparison AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

variable {p : ℕ} [Fact p.Prime]

namespace CalibrationProblem
variable (j : CalibrationProblem p) (x : ℝ) (n b : ℕ)

/-- Score exponent for shift x. -/
def ticks : ℤ := round (x / j.plan.t n b)

/-- Shift actually realized. -/
def tipped : ℝ := j.plan.t n b * (j.ticks x n b : ℝ)

lemma tipped_close :
    |j.tipped x n b - x| ≤ j.plan.t n b / 2 := by
  have ht := j.plan.t_pos n b
  rw [tipped, abs_sub_comm]
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (x / j.plan.t n b)) (abs_nonneg (j.plan.t n b))
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ ht.ne', abs_of_pos ht, mul_one_div] at h
  exact h

def rewardExp : Key → ℤ := Pi.single Key.score (j.ticks x n b)

def reward : (Laurent Key)ˣ :=
  (AddMonoidAlgebra.of _ _).toHomUnits (Multiplicative.ofAdd (j.rewardExp x n b))

lemma reward_val :
    (j.reward x n b : Laurent Key) = single (j.rewardExp x n b) 1 := rfl

lemma reward_inv_val :
    ((j.reward x n b)⁻¹ : (Laurent Key)ˣ).val = single (-(j.rewardExp x n b)) 1 := rfl

lemma eval_reward (σ : ℂ →+* ℂ) (z : Key → ℂˣ) :
    Laurent.eval σ z (j.reward x n b) = (z .score ^ j.ticks x n b : ℂˣ) := by
  rw [reward_val, Laurent.eval_single, rewardExp, Laurent.powz_single, map_one, one_mul]

end CalibrationProblem

namespace MetricComparison

variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}

namespace ArchimedeanPhases

variable (s : ArchimedeanPhases j f w) (x : ℝ) (i : f.I) (b : ℕ)

def rewardArch : ℂˣ := s.z i b .score ^ j.ticks x (f.n i) b

lemma eval_reward (σ : ℂ →+* ℂ) :
    Laurent.eval σ (s.z i b) (j.reward x (f.n i) b) = s.rewardArch x i b :=
  j.eval_reward ..

lemma log_reward :
    j.plan.t (f.n i) b * Real.log ‖(s.rewardArch x i b : ℂ)‖ =
      j.tipped x (f.n i) b := by
  simp [rewardArch, s.radius, s.score, CalibrationProblem.tipped, Real.log_zpow]

end ArchimedeanPhases

namespace PairedEvaluations

variable [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w}
variable (d : PairedEvaluations u s) (x : ℝ) (i : f.I) (b : ℕ)

def rewardLoc : ℂˣ := d.lamp.y i b .score ^ j.ticks x (f.n i) b

lemma eval_reward (a : Bool) (σ : ℂ →+* ℂ) :
    Laurent.eval σ (d.point a i b) (j.reward x (f.n i) b) = d.rewardLoc x i b := by
  rw [j.eval_reward, d.point_score]; rfl

lemma log_reward :
    j.T (f.n i) b * Real.log (ν (d.rewardLoc x i b : ℂ)) =
      j.tipped x (f.n i) b := by
  simp [rewardLoc, d.echo.radius, s.score, CalibrationProblem.tipped, CalibrationProblem.T, Real.log_zpow]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (j.plan.h_pos _).ne', mul_one]

end PairedEvaluations
end MetricComparison

end OAI.NumberTheory.Transcendence.PadicSchanuel
