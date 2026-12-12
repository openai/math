module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Comparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher notes

For the base-circles move there is an opportunity for a
dimension-independent estimate. Shrink at depths varying with
the variables (`riff`). The loss against the torus measure is
bounded by a product; now this is at most an absolute constant
via the sum of the reciprocal depths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith Real

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

def tone (u : J → ℝ) : ℝ :=
  ∏ j, (1 + exp (-u j)) / (1 - exp (-u j))

private theorem tone_each {x : ℝ} (hx : 0 < x) :
    (1 + exp (-x)) / (1 - exp (-x)) ≤ exp (2 * (1/x)) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_le_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))), exp_neg]
  field_simp
  linarith [add_one_le_exp x]

def lilt : ℝ := 9

theorem lilt_one : 1 ≤ lilt := by unfold lilt; norm_num

theorem lilt_pos : 0 < lilt := zero_lt_one.trans_le lilt_one

private theorem tone_bound (u : J → ℝ) (hu : ∀ j, 0 < u j)
    (hs : ∑ j, 1 / u j ≤ 1) :
    0 ≤ tone u ∧ tone u ≤ lilt := by
  have nn (j) : 0 ≤ (1 + exp (-u j)) / (1 - exp (-u j)) :=
    div_nonneg (by positivity)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hu j).le)))
  refine ⟨Finset.prod_nonneg (fun _ _ => nn _),
    (Finset.prod_le_prod₀ (fun _ _ => nn _) (fun _ _ => tone_each (hu _))).trans ?_⟩
  rw [← exp_sum, ← Finset.mul_sum]
  refine (exp_le_exp.mpr (show 2 * ∑ j, 1/u j ≤ 1 + 1 from by linarith)).trans ?_
  rw [exp_add]
  refine (mul_self_le_mul_self (by positivity) exp_one_lt_three.le).trans ?_
  norm_num [lilt]

variable (σ : F →+* completedAt none)

def riff (j : J) := S j * T.tax none σ

theorem riff_pos (j : J) : 0 < T.riff σ j :=
  mul_pos (T.dep j) ((one_div_pos.mpr (T.dep j)).trans_le
    (s.arch_inv_le_eta d.lam_pos.le T.pos.le T.shallow j))

theorem tone_riff : 0 ≤ tone (T.riff σ) ∧ tone (T.riff σ) ≤ lilt := by
  apply tone_bound _ (T.riff_pos σ)
  simp only [riff, ← div_div, ← Finset.sum_div]
  refine div_le_one_of_le₀ ?_ T.tax_nonneg
  unfold tax GrowthBudget.eta
  refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (mul_nonneg d.lam_pos.le
    (s.b_nonneg ..)) T.pos.le))
  refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (T.dep j).le
  simpa using s.h_nonneg none (σ.comp i) j

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
