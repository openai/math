/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck

This file was modified.
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The normalized principal part at the cusp -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane Filter Topology

/-- The width-one cusp parameter. -/
abbrev cuspParameter (τ : ℍ) : ℂ := Function.Periodic.qParam 1 τ

/-- After subtracting the pole, the function tends to the constant term of the modular
invariant at the cusp at infinity. -/
def HasPrincipalPart (f : ℍ → ℂ) : Prop :=
  Tendsto (fun τ => f τ - (cuspParameter τ)⁻¹) atImInfty (𝓝 744)

/-- An eventually convergent normalized expansion gives the cusp limit. -/
theorem hasPrincipalPart_of_expansion (f : ℍ → ℂ) (c : ℕ → ℂ)
    (h : ∀ᶠ τ in atImInfty,
      HasSum (fun n => c n * cuspParameter τ ^ (n + 1)) (f τ - (cuspParameter τ)⁻¹ - 744)) :
    HasPrincipalPart f := by
  obtain ⟨u, hu⟩ := h.exists
  have hq : Tendsto cuspParameter atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty zero_lt_one
  have hsum : Tendsto (fun τ => ∑' n, c n * cuspParameter τ ^ (n + 1))
      atImInfty (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hu.summable.norm (fun n => ?_) ?_
    · simpa using (hq.pow (n + 1)).const_mul (c n)
    · have hnorm : Tendsto (fun τ => ‖cuspParameter τ‖) atImInfty (𝓝 0) := by
        simpa using hq.norm
      have hu_pos : 0 < ‖cuspParameter u‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      filter_upwards [hnorm.eventually (gt_mem_nhds hu_pos)] with τ hτ n
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      gcongr
  rw [tsum_zero] at hsum
  exact tendsto_sub_nhds_zero_iff.mp (hsum.congr' (h.mono fun τ hτ => hτ.tsum_eq))

end OAI.NumberTheory.Transcendence.Modularity
