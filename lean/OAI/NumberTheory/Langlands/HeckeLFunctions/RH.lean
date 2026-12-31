module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Classical RH reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Complex

theorem riemannHypothesis_of_completed
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → completedRiemannZeta s ≠ 0) :
    RiemannHypothesis := by
  suffices h' : ∀ s : ℂ, 1 / 2 < s.re → completedRiemannZeta s ≠ 0 by
    intro s hs ht _
    have hs₀ : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hs
      norm_num at hs
    have hs' : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs₀, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at hs
      rcases hs with hs|⟨(_|n), heq⟩
      · exact hs
      · simp [hs₀] at heq
      · exact (ht ⟨n, by simpa using heq⟩).elim
    rcases lt_trichotomy s.re (1 / 2) with hl|he|hr
    · rw [← completedRiemannZeta_one_sub] at hs'
      exact (h' _ (by rw [sub_re, one_re]; linarith) hs').elim
    · exact he
    · exact (h' _ hr hs').elim
  intro s hs
  by_cases h₁ : s.re < 1
  · exact h s hs h₁
  · intro hz
    apply riemannZeta_ne_zero_of_one_le_re (not_lt.mp h₁)
    have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [riemannZeta_def_of_ne_zero hs₀, hz, zero_div]

theorem riemannHypothesis_of_xi
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.xi s ≠ 0) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_completed
  intro s hs h₁ hz
  have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs₁ : 1 - s ≠ 0 := sub_ne_zero.mpr <| by rintro rfl; norm_num at h₁
  have he : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
    rw [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.xi, completedRiemannZeta_eq]
    field_simp
    ring
  exact h s hs h₁ (by rw [he, hz, mul_zero, zero_div])

end OAI.NumberTheory.Langlands.HeckeLFunctions
