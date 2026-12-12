module

import all OAI.NumberTheory.Transcendence.Geo.Analytic.WirtingerPrimitive
public import OAI.NumberTheory.Transcendence.Geo.Analytic.WirtingerPrimitive
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Planar Wirtinger estimates

Adds a sup norm bound to the one-dimensional dbar solution
of Geo.Analytic.WirtingerPrimitive. Private import-all for
access to moments etc. to unwind the definition.
Also convenience lemmas on `dm 1`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open Analytic.Wirtinger Set Filter Metric
open scoped ContDiff ComplexConjugate Real

variable {f g : ℂ → ℂ} {z : ℂ}

lemma dm_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dm 1 (f + g) z = dm 1 f z + dm 1 g z := by
  simp only [dm, fderiv_add hf hg, map_add, add_apply]

lemma dm_zero (hf : DifferentiableAt ℂ f z) : dm 1 f z = 0 := by
  rw [dm, (isPlus_fderiv hf).minus_eq]; rfl

lemma dm_dir (f : ℂ → ℂ) (z v : ℂ) : dm v f z = conj v * dm 1 f z := by
  simpa [dm] using minus_smul (fderiv ℝ f z) v 1

lemma differentiable_of_dm_zero (hf : DifferentiableAt ℝ f z) (h : dm 1 f z = 0) :
    DifferentiableAt ℂ f z := by
  apply (Analytic.Wirtinger.differentiableAt_iff hf).mpr
  apply ContinuousLinearMap.ext
  intro v
  change dm v f z = 0
  rw [dm_dir, h, mul_zero]

lemma dm_chain (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℂ f z) :
    dm 1 (g ∘ f) z = conj (deriv f z) * dm 1 g (f z) := by
  rw [dm, fderiv_comp z hg (hf.restrictScalars ℝ), (isPlus_fderiv hf).minus_pre,
    hf.fderiv_restrictScalars ℝ]
  exact dm_dir ..

lemma dm_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dm 1 (f * g) z = f z * dm 1 g z + dm 1 f z * g z :=
  dm_smul hf hg

lemma norm_primitive (v z : ℂ) (R : ℝ) {B : ℝ} (h : ∀ y, ‖f y‖ ≤ B) :
    ‖primitive v R f z‖ ≤ 2 * |R| * B := by
  have hb (r : ℝ) : ‖moment v f r z‖ ≤ (2 * B) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ?_)
    have hw : ‖w t‖ = 2 := by simp [w, e]
    rw [norm_smul, hw]
    exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  rw [primitive, norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hb r)) (norm_nonneg _)).trans ?_
  rw [sub_zero, sub_zero, abs_of_pos (show 0 < 2 * π by positivity), norm_neg,
    norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  apply le_of_eq
  field_simp

/-- Local primitive solver for globally smooth data supported within a ball. -/
lemma current_plane {r : ℝ} (hr : 0 < r) (hf : ∀ y, ContDiffAt ℝ ∞ f y)
    (hs : ∀ y, r ≤ ‖y‖ → f y = 0) :
    ∃ u : ℂ → ℂ, (∀ z, ContDiffAt ℝ ∞ u z) ∧
      (∀ z, ‖z‖ < r → dm 1 u z = f z) ∧
      ∀ B, (∀ y, ‖f y‖ ≤ B) → ∀ z, ‖u z‖ ≤ 4 * r * B := by
  refine ⟨primitive 1 (2*r) f, fun _ => contDiffAt_primitive (fun _ => hf _) _, ?_, ?_⟩
  · intro z hz
    refine dm_primitive (fun _ => hf _) (by positivity) (fun w hw => hs _ ?_)
    rw [smul_eq_mul, mul_one]
    have := norm_sub_le (z+w) z
    rw [add_sub_cancel_left] at this
    linarith
  · intro B h z
    refine (norm_primitive _ _ _ h).trans ?_
    rw [abs_of_pos (by positivity)]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
