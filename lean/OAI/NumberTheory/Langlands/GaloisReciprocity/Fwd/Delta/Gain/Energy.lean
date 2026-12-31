module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Grid
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gain energy test

Use grid means of gain at optimizer as lower bounds on energy. If all
these means are bounded above by the trivial value for a constant-slope
profile, the gain must be semistable. We use also the inequality case.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {f : L → ℝ} (hf : Gain f)
include hf

/-- For `x` a test cut, assign slopes `b+c` on it and `b` on the rest.
Compare the grid energy to a quadratic expression in these slopes using
grid overlaps. -/
private theorem grid_energy (x : L) (b c : ℝ) {n : ℕ} (hn : 0 < n) :
    2 * b * gridMean n (fun t => rk (opt f ⊥ ⊤ t)) +
    2 * c * gridMean n (fun t => rk (x ⊓ opt f ⊥ ⊤ t)) ≤
    gridMean n (fun t => f (opt f ⊥ ⊤ t)) +
      (b ^ 2 * gap ⊤ x + (b + c) ^ 2 * rk x) := by
  let O := opt f ⊥ ⊤
  let p (t : ℝ) :=
    t * f (O t) +
      (b ^ 2 - 2 * b * t) * gap (O t) x +
      ((b + c) ^ 2 - 2 * (b + c) * t) * rk (x ⊓ O t)

  have sum (t : ℝ) : gap (O t) x + rk (x ⊓ O t) = rk (O t) := by
    rw [gap, inf_comm, sub_add_cancel]
  have p0 : p 0 = b ^ 2 * gap ⊤ x + (b + c) ^ 2 * rk x := by
    simp only [p, O, hf.opt_zero, zero_mul, mul_zero, sub_zero, zero_add, inf_top_eq]
  have p1 : 0 ≤ p 1 := by
    have h : 0 ≤ f (O 1) - 1 * rk (O 1) := hf.net_opt_nonneg ⊤ 1
    dsimp only [p]
    linear_combination h + sum 1 +
      mul_nonneg (sq_nonneg (b - 1)) (gap_nonneg (O 1) x) +
      mul_nonneg (sq_nonneg (b + c - 1)) (rk_nonneg (x ⊓ O 1))
  rw [← gridMean.mul, ← gridMean.mul, ← gridMean.add, ← p0]
  refine (le_add_of_nonneg_right p1).trans (gridMean.telescope hn _ _ p ?_)
  intro u v hu he
  change (n : ℝ)⁻¹ * (2 * b * rk (O v) + 2 * c * rk (x ⊓ O v)) + p v ≤
    (n : ℝ)⁻¹ * f (O v) + p u
  have huv : u ≤ v := he ▸ le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
  have ho : O v ≤ O u := hf.opt_mono bot_le bot_le le_rfl le_rfl huv
  have h : f (O v) - u * rk (O v) ≤ f (O u) - u * rk (O u) :=
    hf.net_le_opt ⟨bot_le, le_top⟩ u
  rw [← sum u, ← sum v] at h
  rw [← sum v, show (n : ℝ)⁻¹ = v - u by linear_combination -he]
  dsimp only [p]
  linear_combination
    mul_le_mul_of_nonneg_left h hu +
    mul_le_mul_of_nonneg_left (gap_mono_left ho x) (sq_nonneg (b - u)) +
    mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf (le_refl x) ho))
      (sq_nonneg (b + c - u))

/-- Two-slope test for a grid-energy bound `E`, with mean `b`. -/
theorem energy_test (hr : ∀ y, f y ≤ rk y) {E b : ℝ} (hb : 0 ≤ b) (hm : f ⊤ = b * rk (⊤ : L))
    (hE : ∀ n, 0 < n → gridMean n (fun t => f (opt f ⊥ ⊤ t)) ≤ E)
    (x : L) {c : ℝ} (hc : 0 ≤ c) :
    b ^ 2 * rk (⊤ : L) + 2 * c * (f x - b * rk x) - c ^ 2 * rk x ≤ E := by
  suffices b ^ 2 * rk (⊤ : L) + 2 * c * (f x - b * rk x) - c ^ 2 * rk x ≤
      E + 0 * (2 * b * rk (⊤ : L) + 2 * c * rk x) by
    simpa only [zero_mul, add_zero] using this
  have hl : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ge_of_tendsto ((hl.mul_const _).const_add E) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := hf.grid_energy x b c hn
  rw [gap, top_inf_eq] at h
  have ht := hf.le_grid hr ⊤ hn
  simp only [top_inf_eq, hm] at ht
  linear_combination
    h + hE n hn +
    mul_le_mul_of_nonneg_left ht (mul_nonneg zero_le_two hb) +
    mul_le_mul_of_nonneg_left (hf.le_grid hr x hn) (mul_nonneg zero_le_two hc)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain
