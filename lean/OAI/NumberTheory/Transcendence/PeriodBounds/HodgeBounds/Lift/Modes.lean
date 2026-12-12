module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Normalization
public import Mathlib.Data.Nat.Log


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter Topology

namespace PeriodBounds.HodgeBounds.Lift

/-- *Arithmetic estimates* and *p-adic Schanuel* paper λ (here n = log₂ replica number). -/
def lambda (n B : ℕ) : ℝ :=
  (√((2:ℝ)^n * B))⁻¹

lemma lambda_pos (n : ℕ) {B : ℕ} (h : 0 < B) : 0 < lambda n B := by
  unfold lambda
  positivity

lemma lambda_eq (n B : ℕ) : lambda n B = (√B)⁻¹ / (√2)^n := by
  have a : √(2^n) = (√2)^n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by positivity)]
  rw [lambda, Real.sqrt_mul (by positivity), a, mul_inv_rev, div_eq_mul_inv]

lemma signal_zero (k : ℝ) : signal k 0 = k * √(Real.log k) := by
  simp [signal]

lemma signal_replica (k : ℝ) (n : ℕ) :
    signal k n = (√2)^n * signal k 0 := by
  rw [signal_zero, signal, mul_assoc]

/-- "Raw" accounting (divide lengths by √(replica number) first)
or not, the basic mode-width ratio in signal units is the same. -/
lemma lambda_ratio (n B : ℕ) (d k : ℝ) :
    lambda n B * d / signal k 0 = (√B)⁻¹ * d / signal k n := by
  rw [lambda_eq, signal_replica k n, div_mul_eq_mul_div, div_mul_eq_div_div]

lemma lambda_tendsto (n : ℕ) : Tendsto (lambda n) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).inv_tendsto_atTop

/-- Round up to a power (for base `L > 1`). -/
def count (L : ℕ) (target : ℝ) : ℕ :=
  if 1 < L then L ^ Nat.clog L ⌈target⌉₊ else 1

def capped (L B : ℕ) (target : ℝ) : ℕ :=
  if B < count L target then 1 else count L target

lemma capped_pos (L B : ℕ) (x : ℝ) : 0 < capped L B x := by
  unfold capped count
  split_ifs with h _ _ <;> first | exact Nat.zero_lt_one | exact pow_pos (by omega) _

lemma capped_power (L B : ℕ) (x : ℝ) : ∃ j : ℕ, capped L B x = L ^ j := by
  unfold capped count
  split_ifs <;> first | exact ⟨0, (pow_zero _).symm⟩ | exact ⟨_, rfl⟩

lemma capped_le (L B : ℕ) (x : ℝ) : capped L B x ≤ max B 1 := by
  unfold capped
  split <;> omega

/-- Base, amplitude, log₂ replica number and mode counts by cloud parameter B. -/
structure Schedule (L : ℕ) (amp : ℝ) (n : ℕ) (d : ℕ → ℕ) : Prop where
  amp_pos : 0 < amp
  pos (B) : 0 < d B
  power (B) : ∃ j : ℕ, d B = L ^ j
  bound : ∀ᶠ B in atTop, amp ≤ lambda n B * d B ∧ lambda n B * d B < L * amp
  window : ∀ᶠ B in atTop, amp / lambda n B ≤ d B ∧ d B < L * amp / lambda n B
  top : Tendsto d atTop atTop
  little : Tendsto (fun B => (d B : ℝ) / B) atTop (𝓝 0)
  log : Tendsto (fun B => Real.log (d B) / B) atTop (𝓝 0)

/-- Dyadic mode count of *Arithmetic estimates*. -/
def tones (k η : ℝ) (n B : ℕ) : ℕ :=
  capped 2 B (η * √(Real.log k) / lambda n B)

/-- *Arithmetic estimates*: schedules at fixed k and replica number. -/
def ToneSchedules : Prop :=
  ∀ k η : ℝ, 1 < k → 0 < η → ∀ n, Schedule 2 (η * √(Real.log k)) n (tones k η n)

variable (k η : ℝ) (n B : ℕ)

lemma tones_pos : 0 < tones k η n B := capped_pos ..

instance : NeZero (tones k η n B) := ⟨(tones_pos ..).ne'⟩

lemma tones_power : ∃ j : ℕ, tones k η n B = 2 ^ j := capped_power ..

lemma tones_le : tones k η n B ≤ max B 1 := capped_le ..

end PeriodBounds.HodgeBounds.Lift

namespace LocalEstimates.Skiff
open PeriodBounds HodgeBounds.Lift

/-- Taylor mode count for *p-adic Schanuel* polylog paths. -/
def pipes (L : ℕ) (k : ℝ) (n B : ℕ) : ℕ :=
  capped L B (signal k 0 / k^9 / lambda n B)

/-- *p-adic Schanuel*: schedules at fixed k and replica number. -/
def PipeSchedules : Prop :=
  ∀ L : ℕ, 1 < L → ∀ k : ℝ, 1 < k → ∀ n,
    Schedule L (signal k 0 / k^9) n (pipes L k n)

variable (L : ℕ) (k : ℝ) (n B : ℕ)

lemma pipes_pos : 0 < pipes L k n B := capped_pos ..

instance : NeZero (pipes L k n B) := ⟨(pipes_pos ..).ne'⟩

lemma pipes_power : ∃ j : ℕ, pipes L k n B = L ^ j := capped_power ..

lemma pipes_le : pipes L k n B ≤ max B 1 := capped_le ..

end LocalEstimates.Skiff
end OAI.NumberTheory.Transcendence
