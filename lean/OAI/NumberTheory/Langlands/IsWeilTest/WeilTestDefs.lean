module

public import OAI.Analysis.Langlands.FourierDefs

/-!
# Test functions for Weil's explicit formula
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

/-- Compactly supported tests with enough regularity to permit absolutely convergent
sums in both sides of the explicit formula (including the archimedean integral).
Includes smooth tests and autocorrelations of steps. -/
structure IsWeilTest (h : ℝ → ℂ) : Prop where
  continuous : Continuous h
  hasCompactSupport : HasCompactSupport h
  lip : ∃ C > 0, ∀ x : ℝ, ‖h x - h 0‖ ≤ C * |x|
  decay : ∀ σ : ℝ, ∃ C > 0, ∀ t : ℝ, ‖laplace h (σ + Complex.I * t)‖ ≤ C / (1 + t ^ 2)

end OAI.NumberTheory.Langlands
