module

public import OAI.Yamabe.Monopole.GaugeMoment
import OAI.Yamabe.Monopole.MomentMapCoordinates
import OAI.Yamabe.MomentMap.StabilizerNonvanishing

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

namespace Spinor

/-- The properness estimate from `Yamabe.MomentMap` for our moment map. -/
theorem moment_coercive : ∃ c : ℝ, 0 < c ∧ ∀ v : Spinor, c * ‖v‖^2 ≤ ‖moment v‖ := by
  obtain ⟨c,hc,-,h⟩ := Yamabe.MomentMap.coercivity
  refine ⟨c,hc,fun v => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow, ← normSq_toMomentCoordinates, norm_moment_sq_toMomentCoordinates]
  exact h _

theorem moment_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Spinor,
    ‖v‖^2 ≤ C * ‖moment v‖ ∧ ‖moment v‖ ≤ C * ‖v‖^2 := by
  obtain ⟨c,hc,h⟩ := moment_coercive
  let C := max 1 (max c⁻¹ ‖momentB‖)
  refine ⟨C, le_max_left .., fun v => ⟨?_,?_⟩⟩
  · have hc' : c⁻¹ ≤ C := (le_max_left ..).trans (le_max_right ..)
    exact ((le_inv_mul_iff₀ hc).mpr (h v)).trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
  · have hc' : ‖momentB‖ ≤ C := (le_max_right ..).trans (le_max_right ..)
    exact (norm_moment_le v).trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))

theorem moment_eq_zero (v : Spinor) : moment v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    obtain ⟨C,-,h⟩ := moment_bounds
    have := (h v).1
    rw [hv, norm_zero, mul_zero] at this
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  · rintro rfl
    exact moment_zero

end Spinor

end Yamabe.Monopole

end

end

end OAI
