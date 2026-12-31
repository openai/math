module

public import OAI.NumberTheory.Langlands.OC.Divisor
public import OAI.NumberTheory.Langlands.PlacesLocal

/-!
# Divisor value groups via completions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace OC.Divisor

open Langlands

/-- Value group condition equivalently via the local fields. -/
theorem raster_iff {F : LField} (a : Point F) (n : ℕ) :
    Raster n a ↔ (Function.support a).Finite ∧
      ∀ v : Place F, ∃ x : v.Comp, ‖x‖ = Real.exp (a v * n) := by
  constructor
  · intro h
    refine ⟨h.finite, ?_⟩
    intro v
    cases v with
    | finite v =>
      obtain ⟨x, hx⟩ := h.values v
      exact ⟨_, (v.toPlace.norm_algebraMap x).trans hx⟩
    | infinite v =>
      exact ⟨algebraMap ℝ v.Comp _, (norm_algebraMap' ..).trans (Real.norm_of_nonneg (Real.exp_pos _).le)⟩
  · rintro ⟨h,hv⟩
    refine ⟨h,fun v => ?_⟩
    obtain ⟨x, hx⟩ := hv v.toPlace
    obtain ⟨y, hy⟩ := v.toPlace.denseRange.exists_dist_lt x (Real.exp_pos _)
      (ε := Real.exp (a v.toPlace * n))
    refine ⟨y, ?_⟩
    rw [← Place.norm_algebraMap, ← dist_zero_right]
    rw [dist_comm, ← hx, ← dist_zero_right] at hy
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne,
      max_eq_right hy.le, dist_zero_right]
    exact hx

end OC.Divisor
end OAI.NumberTheory.Langlands
